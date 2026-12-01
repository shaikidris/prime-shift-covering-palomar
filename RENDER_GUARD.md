# Challenge renderer compatibility check

On 2026-12-01 the complete candidate `lake-manifest.json` at source commit
`a12c406f12c821a84774b4c845489650b93200fc` was checked using
`merge_renderer_manifest` from Palomar renderer commit
`351a8fde2398f75215fc3e4ada37061d0ef4f151`. The renderer's
`toolchain_verso_commit` resolved Lean `4.35.0` to Verso commit
`304b8561790c50222551c937ce02928df0d5b445`.

| Input | SHA-256 |
| --- | --- |
| Candidate manifest | `4590badfc3e3612b5e04ba6c8045c01aa1fbcf8072d74d68b8ea3d6dfa3253be` |
| Verso manifest | `a38f2d4ccb67a6f7aaeaf3db0360ffce0610c659c5943cd489a1e15bbb13f24f` |
| Candidate Challenge | `8325f83d2c1d8507d236988bef8cb71caf7a75626ff73267138e460cb4ce9350` |

The renderer's merge function accepted both full manifests and produced 18
merged packages. The candidate manifest was byte-identical to the `fb9f512`
Linux snapshot used for the call; the source commit above was clean and had
the same manifest and Challenge hashes. This is a manifest-compatibility
result only. It is not a rendered Challenge, a full verifier run, or independent
mathematical review. The guard must be repeated on the final release commit
and made a prerequisite of any expensive rendering or release rehearsal.
