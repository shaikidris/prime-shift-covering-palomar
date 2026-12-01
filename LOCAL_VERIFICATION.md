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
