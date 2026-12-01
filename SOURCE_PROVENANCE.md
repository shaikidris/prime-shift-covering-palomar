# Source and dependency provenance

| Role | Repository or source | Commit |
| --- | --- | --- |
| Informal manuscript | Local `prime-siblings` manuscript, Theorem 1 | `166b98a838bf548afd9bdbff566603af450bfd3c` |
| Extracted proof development | Local `prime-siblings-palomar` research repository | `cef4e1956c0148696f8deb06e61a4174054a40de` |
| Trusted Challenge dependency | `leanprover-community/mathlib4` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Solution dependency | `AlexKontorovich/PrimeNumberTheoremAnd` | `2c476fa6441c607096d93c8fc7ac0a227a655dae` |

This repository contains the selected proof development and is not a thin
wrapper. The informal manuscript commit identifies the mathematical source;
the research-development commit identifies the local extraction source. The
Mathlib and PNT+ commits are Lake dependency pins, not alternate paper or
formalization versions. The PNT+ pin is the module-system revision tested with
the same Lean, Mathlib and transitive dependency versions as the source proof.

`SubmissionAudit.lean` and `audit/DefinitionFidelity.lean` are deliberately
retained as local audit checks. They are not dependencies of the three selected
Challenge and Solution roots. Their presence is recorded separately from the
selected proof cone.
