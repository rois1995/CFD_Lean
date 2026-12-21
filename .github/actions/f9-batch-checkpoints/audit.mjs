import { spawnSync } from 'node:child_process'
import { mkdirSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'

export async function audit(options) {
  const { client, childEnv, username, root, context, manifests, install, evidence,
          metadata, read, sha, deadline, index, writeIndex } = options
  const byManifest = new Map()
  const attempted = new Map()
  for (const page of read(metadata)) {
    for (const artifact of page.artifacts) {
      const marker = /^f9-batch-plan-([0-9a-f]{64})-a\d+$/.exec(artifact.name)
      if (marker && !artifact.expired) {
        attempted.set(marker[1],artifact.id)
      }
      const match = /^f9-batch-([0-9a-f]{64})-(\d+)-a(\d+)$/.exec(artifact.name)
      if (!match || artifact.expired) {
        continue
      }
      const [, identity, rawCheckpoint] = match
      const checkpoint = Number(rawCheckpoint)
      if (!Number.isSafeInteger(checkpoint)) {
        throw new Error('Artifact checkpoint index is invalid')
      }
      if (!byManifest.has(identity)) {
        byManifest.set(identity, [])
      }
      byManifest.get(identity).push({ ...artifact, checkpoint })
    }
  }

  function run(script, ...args) {
    const checked = spawnSync('/usr/bin/sudo', [
      'systemd-run', '--scope', '--quiet', '-p', 'MemoryMax=8G', '-p', 'MemorySwapMax=0',
      'sudo', '-u', username, '/usr/bin/env', '-i', ...Object.entries(childEnv)
        .map(([key, value]) => `${key}=${value}`),
      '/usr/bin/python3', join(root, '.github/scripts', script), ...args
    ], { cwd: evidence, encoding: 'utf8', env: childEnv })
    if (checked.status !== 0) {
      process.stderr.write(checked.stderr || '')
      throw new Error(`Independent checkpoint verification failed in ${script}`)
    }
    return JSON.parse(checked.stdout)
  }

  async function visit(file) {
    const manifest = read(file)
    const identity = manifest.sha256
    if (!/^[0-9a-f]{64}$/.test(identity)) {
      throw new Error('Invalid audit assignment identity')
    }
    const shard = join(evidence, identity)
    mkdirSync(shard)
    if (attempted.has(identity)) {
      const marker = join(shard,'marker')
      await client.downloadArtifact(attempted.get(identity), { path: marker })
      if (sha(join(marker,'manifest.json')) !== sha(file)) {
        throw new Error(`Published attempt marker has a different assignment: ${identity}`)
      }
      rmSync(marker,{recursive:true})
    }
    const saved = { manifest_sha256: identity, uploads: [] }
    index.push(saved)
    for (const entry of (byManifest.get(identity) || []).sort((a, b) => a.checkpoint - b.checkpoint || a.id - b.id)) {
      if (Date.now() / 1000 + 300 > deadline) {
        throw new Error(`Audit approaching deadline at ${identity}/${entry.checkpoint}`)
      }
      if (!Number.isSafeInteger(entry.id) || entry.id <= 0) {
        throw new Error('Checkpoint artifact ID is invalid')
      }
      const downloaded = join(shard, `download-${entry.id}`)
      await client.downloadArtifact(entry.id, { path: downloaded })
      const envelope = join(downloaded, 'checkpoint.json')
      if (sha(join(downloaded, 'manifest.json')) !== sha(file) ||
          read(envelope).number !== entry.checkpoint) {
        throw new Error(`Downloaded checkpoint has different assignment or index: ${entry.name}`)
      }
      const verified = run('f9_batch_one_checkpoint.py', install, file, downloaded)
      saved.uploads.push({ name: entry.name, id: entry.id, envelope_sha256: sha(envelope), result: verified })
      writeIndex()
      rmSync(downloaded, { recursive: true })
    }
    const auditIndex = join(shard, 'verified.json')
    writeFileSync(auditIndex, JSON.stringify(saved) + '\n', { flag: 'wx' })
    const children = run('f9_batch_audit_children.py', file, auditIndex, shard)
    for (const child of children) {
      if (byManifest.has(child) || attempted.has(child)) {
        await visit(join(shard, `${child}.json`))
      }
    }
  }

  try {
    for (const name of context) {
      await visit(join(manifests, name))
    }
  } finally {
    writeIndex()
  }
}
