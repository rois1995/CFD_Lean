# Qualified releases and private installation

A qualified bundle ties the exact Linux x86-64 native executables to
their build logs, Lean and compiler pins, accepted scientific results,
and machine replays. The distribution authority verifies and signs the
exact manifest. The ordinary source release and the private bundle have
separate release records.

| Path | Runtime authority and evidence |
| --- | --- |
| First-order Burgers Rusanov SSPRK3 | The exact FP3 executable SHA-256 selects the administrator-installed record at `/usr/share/cfdlean/fp3-qualified/<sha256>.json`. Its scientific revision and checker are pinned by the accepted native selector. |
| Periodic uniform HO64 Burgers MUSCL and WENO | Each method has an independent file at `/usr/share/cfdlean/ho-binary64-qualified/<method>/<sha256>.json`. The two method IDs are `burgers-muscl-vanleer-ssprk3` and `burgers-weno-js5-ssprk3`. |
| Fixed periodic MD64 Burgers and Euler | The captured ordinary solver trace and the route-specific replay executable provide the checked certificate. |
| Segmented F6 replay from v0.5.0 | The archived cases and native drivers cover the replays recorded in the manifest. Each receipt binds its discrete trajectory, binary, case, method and covered prefix. |
| Conditional exact entropy | The C5 and MD64 results retain their theorem premises. Native rounded diagnostics and empirical convergence are separate records. |

An otherwise eligible FP3 or HO64 request with a missing or mismatched
qualification reports `native-qualification-unavailable`. FP2 follows
its pre-existing qualification path. This bundle provides the three
FP3 and HO64 records listed above. [Saved-run methods](run-output.md) ·
[MD64 scope and replays](md64.md).

## Assemble and review a bundle

Use a fresh checkout with the pinned Lean and Mathlib toolchain, Linux
x86-64, Python 3.12, Git, GNU binutils, `bubblewrap` and `gdb`.
The capture requires the build commands and the native environment
observations. Use an empty local build directory and the pinned
dependency cache. The repository `VERSION` supplies the product version
for v0.5.0 and later captures. For a tagged bundle, check out the verified
annotated tag from the first-parent history of `origin/main`.

```bash
git fetch origin main --tags
git worktree add --detach /tmp/cfdlean-v0.5.0 v0.5.0
cd /tmp/cfdlean-v0.5.0
python3 scripts/capture_qualified_release.py "$PRIVATE_STAGE/payload" \
  --version v0.5.0 --tag v0.5.0
python3 scripts/qualified_release.py "$PRIVATE_STAGE/payload" "$PRIVATE_STAGE/bundle" \
  --valid-from "$AUTHORIZED_VALID_FROM_UTC" --expires "$AUTHORIZED_EXPIRES_UTC"
```

Set `PRIVATE_STAGE` to an administrator-controlled private staging
directory. Supply the agreed UTC dates in `YYYY-MM-DDTHH:MM:SSZ` form.
Using the same captured bytes and dates produces the same
`payload.tar.gz` and `manifest.json`. Build logs from separate
recompilations and native timings are measurements for their own build
environment. Run capture and assembly as an unprivileged user. From
v0.6.0 the assembler reruns the native Euler verifiers against the exact
report and trace bytes before writing the manifest. The installer checks
the signed member identities and does not execute the bundled verifiers.
The reviewer checks the final tagged package, its replays and digests
before the authority signs it.

The authority signs the unchanged manifest in the namespace
`cfdlean-qualified-release-v1`. Its pre-provisioned allowed-signers
file and authorized principal come from the trusted installation
environment. Keep the bundle, signed record material and package
digests on the approved private channel. Public workflows can publish
unsigned drafts and test receipts labeled `not for distribution`.
The FP3 workflow run and the release gate both label the historical
`fp3-native-replay` upload as test evidence. Its reviewed native job
and artifact identifier retain their exact binding.
[OpenSSH signature verification](https://man.openbsd.org/ssh-keygen#-Y).

## Install, update and roll back

On Linux, point the installer at the delivered directory containing
`manifest.json`, `manifest.sig` and `payload.tar.gz`. The operator
supplies the trust anchor and principal and may supply the authority's
revocation file with `--revocations`. Protect the trust anchor and
installation root with administrative ownership.

```bash
sudo python3 scripts/install_qualified_release.py install "$DELIVERED_BUNDLE" \
  --allowed-signers /etc/cfdlean/allowed_signers --principal "$AUTHORIZED_PRINCIPAL"
```

The installer verifies the signature, time interval, exact archive
members and their digests, and the method and executable pairing. It
writes the three verified records before switching one generation link.
The selected executables are in
`/usr/local/lib/cfdlean/qualified/current/bin`. An interrupted update
keeps either the previous complete selection or the new complete
selection. Different bytes for an existing executable and method
record cause refusal before replacing any installed record. Repeat
`install` for an upgrade with its approved package. The command
prints the selected manifest SHA-256.

```bash
sudo python3 scripts/install_qualified_release.py rollback "$PREVIOUS_MANIFEST_SHA256" \
  --allowed-signers /etc/cfdlean/allowed_signers --principal "$AUTHORIZED_PRINCIPAL"
sudo python3 scripts/install_qualified_release.py withdraw "$EXECUTABLE_SHA256"
```

Rollback verifies the stored manifest and its signature, checks the
current validity and trust configuration, and requires the original
records to still be installed. A withdrawal removes the three
qualification records for the selected executable digest. New eligible
solver requests then report `native-qualification-unavailable`.
The solver's runtime checks use those administrator-installed records.
F6 cases and examples are installed in `current/share/cfdlean/f6` alongside
the native programs in `current/bin`. Existing case files keep their
original dispatch. Enable the versioned `segmented_certificate` section
when starting a new segmented run. Keep each journal paired with the
binary that wrote it. After an upgrade, use the archived executable from
that generation or start a new journal with the upgraded executable.
See the [segmented replay guide](f6-segmented-replay.md).

Signature, expiry and revocation enforcement occurs at install,
upgrade or rollback. The administrator withdraws an installed
permission when it expires or should be revoked. Repeat withdrawal
safely if a previous operation was interrupted. An explicit fresh
install of a currently authorized package can publish the records again.
Rollback requires the earlier records to still be present.

## Reproduce success and refusal

The complete installed-native smoke uses an isolated staging root and
an ephemeral test signer. It runs actual FP3, HO64 MUSCL and HO64 WENO
cases, swaps the method records in a test namespace, then tests
withdrawal. Run the command for your bundle version from the source
checkout that produced it.

Use this command for a draft bundle from a release before v0.6.0.

```bash
python3 benchmarks/ReviewCases/qualified_release_install.py --native-bundle "$DRAFT_BUNDLE"
```

For the technical v0.5.0 check, the draft and tagged test bundles can be
verified under the existing isolated test authority. Pass the previous
bundle for the upgrade and rollback control. The `--f6-full` option
runs the installed matrix against the selected package, including
resumption from a committed checkpoint and rejection of altered data.
The command records both executable and case digests in the receipts.

```bash
python3 benchmarks/ReviewCases/qualified_release_install.py \
  --native-bundle "$CURRENT_TEST_BUNDLE" \
  --previous-native-bundle "$PREVIOUS_TEST_BUNDLE" \
  --f6-full --f6-evidence "$PRIVATE_STAGE/f6-install-receipts"
```

For the technical v0.6.0 check, supply both historical comparison
directories. Each directory contains `fv1d` and `fv2d` built from the
baseline revision specified in its frozen matrix and its full SHA in
`revision.txt`. Name the directories
`f7` and `f8` inside the path passed to `--euler-baselines`. The harness
installs the selected bundle first and exercises both Euler matrices
from temporary writable directories. The F7/F8 digests and row outcomes
are retained separately from the F6 receipts. Each F7 method record links
the original native report by digest and checks its step coverage against
the replay receipt. Each F8 method record links the native trace and
replay receipt. Package validation checks the native and reference
stage schedules against the fixed schedule in the shipped case. Both
families link each method's theorem to its accepted binding map.

Use this command for a fresh v0.6.0 installation.

```bash
python3 benchmarks/ReviewCases/qualified_release_install.py \
  --native-bundle "$CURRENT_TEST_BUNDLE" \
  --f6-evidence "$PRIVATE_STAGE/f6-install-receipts" \
  --euler-baselines "$PRIVATE_STAGE/baselines" \
  --euler-evidence "$PRIVATE_STAGE/euler-install-receipts"
```

Use a v0.5.0 draft fixture as the predecessor of a v0.6.0 draft fixture.
Use the previous tagged bundle for a tagged v0.6.0 test. The installer
checks these stage transitions even under the isolated test authority.

```bash
python3 benchmarks/ReviewCases/qualified_release_install.py \
  --native-bundle "$CURRENT_TEST_BUNDLE" \
  --previous-native-bundle "$SAME_STAGE_PREVIOUS_TEST_BUNDLE" \
  --f6-full --f6-evidence "$PRIVATE_STAGE/f6-install-receipts" \
  --euler-baselines "$PRIVATE_STAGE/baselines" \
  --euler-evidence "$PRIVATE_STAGE/euler-install-receipts"
```

Installed users can generate and verify their own traces with the commands
in the [v0.6.0 migration guide](upgrade-v0.6.md).

For authority acceptance, use the actual delivered package with the
approved trust anchor before exercising its installed `fv1d`. Record
the installer-reported manifest digest, the saved run's executable
digest and its qualification record digest. Inspect the accepted
`guarantees.results` row and confirm refusal in an isolated namespace
with the selected runtime record absent. The [saved-run guide](run-output.md)
describes the request files. The [MD64 guide](md64.md) gives independent
Euler and Burgers replays with the packaged replay executables.

The private distribution stage currently awaits the authorized signing
configuration and approved private delivery channel. The public source
revision and unsigned fixture results are tracked in the release and
review records. [Qualified release contract](../../specifications/CONTRACTS-FV-QUALIFIED-RELEASE-proposal.md).
