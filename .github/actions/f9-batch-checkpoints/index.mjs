import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { copyFileSync, mkdirSync, readdirSync, readFileSync, renameSync, rmSync, writeFileSync } from 'node:fs'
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

try {
  for (const name of context) {
    const file = join(manifests, name)
    const manifest = read(file)
    if (!/^[0-9a-f]{64}$/.test(manifest.sha256)) {
      throw new Error('Invalid assignment identity')
    }
    const shard = join(evidence, manifest.sha256)
    mkdirSync(shard)
    copyFileSync(file, join(shard, 'manifest.json'))
    const saved = { manifest_sha256: manifest.sha256, uploads: [] }
    index.push(saved)
    openGroups += manifest.groups.length
    for (let checkpoint = 0; checkpoint * 16 < manifest.groups.length; checkpoint++) {
      if (Date.now() / 1000 + 7500 > deadline) {
        break
      }
      const target = join(shard, `checkpoint-${checkpoint}`)
      const result = spawnSync('/usr/bin/sudo', [
        'systemd-run', '--scope', '--quiet', '-p', 'MemoryMax=8G', '-p', 'MemorySwapMax=0',
        'sudo', '-u', username, '/usr/bin/env', '-i', ...Object.entries(childEnv)
          .map(([key, value]) => `${key}=${value}`),
        '/usr/bin/python3', join(root, 'scripts/f9_batch_shard.py'),
        '--install', install, '--target', target, '--manifest', file,
        '--checkpoint', String(checkpoint), '--deadline', String(deadline)
      ], { cwd: evidence, stdio: 'inherit', env: childEnv })
      if (result.status !== 0) {
        throw new Error(`Checkpoint creation failed for ${manifest.sha256}/${checkpoint}`)
      }
      const envelope = join(target, 'checkpoint.json')
      const rows = read(envelope).receipts
      if (!rows.length) {
        break
      }
      copyFileSync(file, join(target, 'manifest.json'))
      const artifactName = `f9-batch-${manifest.sha256}-${checkpoint}-a${attempt}`
      const files = readdirSync(target).map((entry) => join(target, entry))
      const upload = await client.uploadArtifact(artifactName, files, target, {
        retentionDays: 7,
        compressionLevel: 0
      })
      if (!Number.isSafeInteger(upload.id) || upload.id <= 0) {
        throw new Error(`Upload did not return an artifact ID for ${artifactName}`)
      }
      const downloaded = join(shard, `download-${checkpoint}`)
      await client.downloadArtifact(upload.id, { path: downloaded })
      if (sha(join(downloaded, 'checkpoint.json')) !== sha(envelope) ||
          sha(join(downloaded, 'manifest.json')) !== sha(file)) {
        throw new Error(`Downloaded checkpoint does not match the exported checkpoint ${artifactName}`)
      }
      const checked = spawnSync('/usr/bin/sudo', [
        'systemd-run', '--scope', '--quiet', '-p', 'MemoryMax=8G', '-p', 'MemorySwapMax=0',
        'sudo', '-u', username, '/usr/bin/env', '-i', ...Object.entries(childEnv)
          .map(([key, value]) => `${key}=${value}`),
        '/usr/bin/python3', join(root, '.github/scripts/f9_batch_one_checkpoint.py'),
        install, file, downloaded
      ], { cwd: evidence, encoding: 'utf8', env: childEnv })
      if (checked.status !== 0) {
        process.stderr.write(checked.stderr || '')
        throw new Error(`Independent checkpoint verification failed for ${artifactName}`)
      }
      const verified = JSON.parse(checked.stdout)
      saved.uploads.push({ name: artifactName, id: upload.id, envelope_sha256: sha(envelope),
                           result: verified })
      openGroups -= Object.keys(verified.committed).length
      rmSync(downloaded, { recursive: true })
      rmSync(target, { recursive: true })
      if (rows.length < Math.min(16, manifest.groups.length - 16 * checkpoint)) {
        break
      }
    }
  }
} finally {
  const pending = join(evidence, 'index.pending')
  writeFileSync(pending, JSON.stringify(index) + '\n', { flag: 'wx' })
  renameSync(pending, join(evidence, 'index.json'))
}

if (openGroups) {
  throw new Error(`${openGroups} groups in this assigned shard remain open`)
}
