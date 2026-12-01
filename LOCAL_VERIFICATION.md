# Local verification receipt

On 2026-12-01 the committed candidate source at `86d3458` was copied as a Git
archive into the `colima-palomar` Linux ARM64 VM. The archive SHA-256 was
`1e70ef378dd34e5de08077b91b439357e4d3cc965e37d6056efb044aa30069a7`
on both hosts. The VM used Lean `4.35.0` and PNT+ at
`2c476fa6441c607096d93c8fc7ac0a227a655dae`, with the pinned Mathlib cache.

- The current Palomar source-format preflight checked the 69 candidate Lean
  files and reported zero issues.
- `lake build Challenge Solution SubmissionAudit` succeeded on Linux. The
  three theorem roots and five shared definitions printed only the standard
  axioms `propext`, `Classical.choice`, and `Quot.sound`.
- Sandboxed `lake comparator` with a temporary configuration adding
  `enable_nanoda: true` to the committed three-theorem configuration reported
  that NanoDa and Lean's kernel both accepted the solution. The five named
  definitions are fixed in Challenge; the committed configuration selects no
  definition holes.

Source SHA-256: `Challenge.lean`
`8325f83d2c1d8507d236988bef8cb71caf7a75626ff73267138e460cb4ce9350`;
`Solution.lean`
`3c5f5dd88b0c17d642bf87d1772d7365e11c73e2692343fb6f05b4aba6d9aaac`;
`comparator.json`
`eee6030cebc42bf4562967fb1e323eaa6482aac5293b1063585323294bd233f9`;
`lake-manifest.json`
`4590badfc3e3612b5e04ba6c8045c01aa1fbcf8072d74d68b8ea3d6dfa3253be`.

Build log SHA-256:
`b198ff9471cff62579d6efcaffa64ac534faeb56996f9744196897071539d527`;
Comparator log SHA-256:
`c7ac573d9b288596f32d32f638b63b35466268dd69db78a687ea131d6cfcbf9d`.
The logs are retained in `~/palomar/prime-shifts-theorem1-build.log` and
`~/palomar/prime-shifts-theorem1-comparator.log` on the local VM.

This is a local ARM64 replay with the checkers bundled with Lean, not a
Palomar service verification or a replay of its exact pinned workflow. The
independent manuscript-fidelity review, complete verifier preflight, final
source-snapshot audit, and handoff package remain.

## Updated candidate replay

On 2026-12-01, candidate commit `fb9f512` was checked separately. Its Git
archive SHA-256 was
`288feea5612f096055727f958c6a1bf3346f87b9fde7b6859f6744582e883362`.
The metadata, Comparator-configuration, and source-format validation functions
from Palomar verifier revision `351a8fde2398f75215fc3e4ada37061d0ef4f151`
accepted it; the source scan found zero issues among 69 files. Lean's own
`--deps-json` parser confirmed all 69 source headers are modules.

The Linux build and sandboxed Comparator replay with bundled NanoDa and Lean
both passed for that snapshot. `Solution.lean` SHA-256 was
`0bffce33660f0782b6e0b22f2788692f3373e2e0d4dc88bb22fd91a482e8c91a`;
`formalization.yaml` was
`8455b0fd6dd2adb985b54b80c82300864d2ad741bb3a506a5388165faa1f6319`;
the build log was
`701e3058e8b3750e7e4b743c2dd7d86fec19bfccef6cab4a82db1c3fe50dd188`;
and the Comparator log was
`852640d6b732e0b96713ea77aa181c362144e59f8177a14af707d7ac811f6836`.
The candidate's Challenge, Comparator config, manifest, and temporary NanoDa
configuration retained the hashes listed above. The updated logs are retained
in `~/palomar/prime-shifts-theorem1-fb9f512-build.log` and
`~/palomar/prime-shifts-theorem1-fb9f512-comparator.log` on the VM.
This selective local preflight does not constitute the full verifier workflow.

## Full-workflow host capacity

The current verifier's capacity diagnostic was run on the local VM on
2026-12-01. It returned `provider.host_below_profile`: the VM is `aarch64`,
while the published standard profile requires `x86_64`. The profile also
requires at least 20 GiB free workspace; the VM had about 4.3 GiB free. The
local ARM64 replay above remains evidence for its exact snapshot, but it is
not a full-profile verifier run.

## Challenge source audit

On 2026-12-01, Palomar verifier revision
`351a8fde2398f75215fc3e4ada37061d0ef4f151`'s
`audit_challenge_sources` function was run locally against the sources reported
by Lean `--src-deps` for the `fb9f512` Linux snapshot. After deduplication, it
reported six source paths, Mathlib as an allowlisted dependency, high trust,
and no untrusted sources. The six are Lean's `Init` and five Mathlib sources;
the verifier checked the Mathlib source files against their pinned Git objects.
The later candidate commit `10c8a7d` leaves Challenge, Solution, Comparator,
manifest, Lakefile and toolchain byte-identical to `fb9f512` and adds the
separate fidelity-audit file. This focused check does not reproduce the full
verifier's protected Challenge compilation or its complete workflow.

## Separately compiled Challenge diagnostic

On 2026-12-01, the `fb9f512` Challenge source was compiled directly with Lean
`4.35.0` inside the local Linux bubblewrap sandbox. Its `LEAN_PATH` contained
only the pinned Lean toolchain and build directories for Mathlib and its pinned
supporting packages; PNT+ and candidate Solution paths were not on that search
path. The sandbox hid the host home directory and had no network namespace
access. The resulting Challenge `.olean` SHA-256 was
`6e73f10a13621af40c2e9b81d353944099b7ce8067eee530ab29a50729e66428`.

That separately compiled Challenge was exported in a second sandbox with the
same trusted-only search path. Its export SHA-256 was
`9dba3b7e667a709e166e67aa0a894a9ed5c5cb4281ad02e794538b66fec5df36`.
Sandboxed `lake comparator --challenge-from-export` compared that export with
a freshly exported `fb9f512` Solution and reported acceptance by both NanoDa
and Lean. Its log SHA-256 was
`94459e9e6019c97ffe0c601edf3d3a02f89625e06cbc1be0d26e9accf2c37b66`;
the log and Challenge artifacts remain under `~/palomar` on the local VM.

Comparator's `--challenge-from-export` does not itself establish that an
export came from a particular source; the source-to-export link above relies on
this locally controlled compilation and recorded hashes. This is not the
current Palomar verifier's protected-build workflow and does not replace its
full-profile replay or an independent mathematical fidelity review.
