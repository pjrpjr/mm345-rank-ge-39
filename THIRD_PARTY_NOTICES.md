# Third-Party Notices

This repository is licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE)).

## `YangBounds/` — Verbatim Vendored Dependency

The 51 Lean 4 source files in `YangBounds/` (enumerated with SHA-256 checksums in
`THIRD_PARTY_YANG_BOUNDS_SHA256.txt`) are copied **verbatim and unmodified** from:

- **Repository:** https://github.com/Justus42/matmul-rank-n2m
- **Commit:** `16e2a5a5cad8e26c9f3200e93440660c2e119ca3`
- **Source path:** `lean/YangBounds/*.lean`
- **Author:** Justus Jeserigk (`Justus42`)
- **Registry entry:** `PALOMAR-2026-12-19-000180`
- **License:** Apache License, Version 2.0 (upstream `LICENSE` matches `LICENSE` in this repository)

Reason for vendoring: `Justus42/matmul-rank-n2m` places its Lean package under `subDir = "lean"`.
In Palomar preflight run `50947428635`
(https://github.com/pjrpjr/mm345-rank-ge-39/actions/runs/50947428635), declaring it as a Lake git
dependency with `subDir = "lean"` failed inside the `bwrap` sandbox with
`error: read-only file system (error code: 30)` on `.lake/packages/yang_bounds/lean/.lake`, because
`PalomarSubmission`'s `materialize_packages` creates writable `.lake/{build,config}` directories
only at the package root (`.lake/packages/yang_bounds/.lake`). Vendoring the exact unmodified
transitive closure of `YangBounds.Basic` and `YangBounds.C425End` leaves Mathlib as the sole
external dependency and preserves byte-for-byte fidelity with the upstream Apache-2.0 files.

No changes were made to any file under `YangBounds/`.
