import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { copyFileSync, existsSync, mkdirSync, readdirSync, readFileSync, renameSync, rmSync, writeFileSync } from 'node:fs'
import { homedir, userInfo } from 'node:os'
import { join, resolve } from 'node:path'
import { DefaultArtifactClient } from '@actions/artifact'

const input = (key) => {
  const value = process.env[`INPUT_${key.toUpperCase()}`]
  if (!value) {
    throw new Error(`Missing action input ${key}`)
  }
  return value
}
const read = (file) => JSON.parse(readFileSync(file, 'utf8'))
const sha = (file) => createHash('sha256').update(readFileSync(file)).digest('hex')
const install = resolve(input('install'))
const manifests = resolve(input('manifests'))
const evidence = resolve(input('evidence'))
const deadline = Number(input('deadline'))
const root = resolve(process.env.GITHUB_WORKSPACE)
const attempt = process.env.GITHUB_RUN_ATTEMPT
if (!Number.isFinite(deadline) || !/^\d+$/.test(attempt)) {
  throw new Error('Invalid batch deadline or Actions attempt')
}
const client = new DefaultArtifactClient()
const context = readdirSync(manifests).filter((entry) => entry.endsWith('.json')).sort()
mkdirSync(evidence, { recursive: true })
const index = []
let openGroups = 0
const username = userInfo().username
const childEnv = {
  HOME: homedir(),
  PATH: '/usr/bin:/bin',
  LC_ALL: 'C.UTF-8',
  PYTHONPATH: [join(root, '.github/scripts'), join(root, 'scripts')].join(':')
}

function writeIndex() {
  const pending = join(evidence, 'index.pending')
  writeFileSync(pending, JSON.stringify(index) + '\n', { flag: 'wx' })
  renameSync(pending, join(evidence, 'index.json'))
}

if (process.env.INPUT_METADATA) {
  const { audit } = await import('./audit.mjs')
  await audit({ client, childEnv, username, root, context, manifests, install, evidence,
                metadata: resolve(process.env.INPUT_METADATA), read, sha, deadline, index, writeIndex })
} else {
  try {
    const plans = context.map((name) => {
      const file = join(manifests, name)
      return [file, read(file)]
    })
    plans.sort((a, b) => Number(b[1].family.startsWith('nominal-refusal-'))
      - Number(a[1].family.startsWith('nominal-refusal-')))
    for (const [file, manifest] of plans) {
      if (manifest.groups.length === 0) continue
      if (!/^[0-9a-f]{64}$/.test(manifest.sha256)) {
        throw new Error('Invalid assignment identity')
      }
      const shard = join(evidence, manifest.sha256)
      mkdirSync(shard)
      copyFileSync(file, join(shard, 'manifest.json'))
      const saved = { manifest_sha256: manifest.sha256, uploads: [] }
      index.push(saved)
      openGroups += manifest.groups.length
      // Persist the attempt marker before running a case, including a singleton retry.
      const marker = `f9-batch-plan-${manifest.sha256}-a${attempt}`
      const uploaded = await client.uploadArtifact(marker,[join(shard,'manifest.json')],shard,{retentionDays:7})
      if (!Number.isSafeInteger(uploaded.id) || uploaded.id <= 0) {
        throw new Error(`Upload did not return an artifact ID for ${marker}`)
      }
      for (let checkpoint = 0; checkpoint * 16 < manifest.groups.length; checkpoint++) {
        if (Date.now() / 1000 + 7500 > deadline) {
          break
        }
        const target = join(shard, `checkpoint-${checkpoint}`)
        const result = spawnSync('/usr/bin/sudo', [
          'systemd-run', '--scope', '--quiet', '-p',
          ['affine', 'nominal-muscl-stage', 'nominal-refusal-stage', 'producer-muscl-stage'].includes(manifest.family) ? 'MemoryMax=4G' : 'MemoryMax=8G', '-p', 'MemorySwapMax=0',
          'sudo', '-u', username, '/usr/bin/env', '-i', ...Object.entries(childEnv)
            .map(([key, value]) => `${key}=${value}`),
          '/usr/bin/python3', join(root, 'scripts/f9_batch_shard.py'),
          '--install', install, '--target', target, '--manifest', file,
          '--checkpoint', String(checkpoint), '--deadline', String(deadline)
        ], { cwd: evidence, stdio: 'inherit', env: childEnv })
        const envelope = join(target, 'checkpoint.json')
        if (result.status !== 0 && !existsSync(envelope)) {
          throw new Error(`Checkpoint creation failed for ${manifest.sha256}/${checkpoint}`)
        }
        const rows = read(envelope).receipts
        if (!rows.length) {
          break
        }
        copyFileSync(file, join(target, 'manifest.json'))
        const artifactName = `f9-batch-${manifest.sha256}-${checkpoint}-a${attempt}`
        const files = ['manifest.json', 'checkpoint.json', ...rows.flatMap(([id]) => [
          `${id}.json`, `${id}.tar.gz`
        ])].map((entry) => join(target, entry))
        const upload = await client.uploadArtifact(artifactName, files, target, {
          retentionDays: 7,
          compressionLevel: 0
        })
        if (!Number.isSafeInteger(upload.id) || upload.id <= 0) {
          throw new Error(`Upload did not return an artifact ID for ${artifactName}`)
        }
        saved.uploads.push({ name: artifactName, id: upload.id, envelope_sha256: sha(envelope) })
        writeIndex()
        const outcomes = rows.map(([id]) => read(join(target, `${id}.json`)).status)
        openGroups -= outcomes.filter((status) => status === 'committed').length
        rmSync(target, { recursive: true })
        if (rows.length < Math.min(16, manifest.groups.length - 16 * checkpoint)) {
          break
        }
      }
    }
  } finally {
    writeIndex()
  }

  if (openGroups) {
    throw new Error(`${openGroups} groups in this assigned shard remain open`)
  }
}
