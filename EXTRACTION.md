# Theorem 1 extraction

Source: `prime-siblings-palomar` commit `cef4e19`, with the module-system trial described in that repository’s `THEOREM1_AUDIT.md`. This repository contains the local import closure of `Challenge`, `Solution`, and `SubmissionAudit`, not the full research development.

The PNT+ pin is `2c476fa6441c607096d93c8fc7ac0a227a655dae`; it uses Lean 4.35.0 and the same Mathlib and other dependency revisions as the source proof. Twelve selected bridge/entry files use `module`, public imports and exposed declarations. Challenge statements retain their source content.

No proof check from the source repository establishes verification of this extracted repository. The current Palomar verifier, sandboxed Comparator, independent replay and independent fidelity review must be run on the final candidate snapshot.

On 2026-12-01, the current Palomar source-format preflight reported zero issues
across the 69 extracted Lean sources. A focused local build of `Challenge`,
`Solution`, and `SubmissionAudit` succeeded with the new PNT+ pin; the three
roots reported only `propext`, `Classical.choice`, and `Quot.sound`. These checks
are preliminary and do not replace the Linux sandboxed replay for this snapshot.
