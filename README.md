# `mm345-rank-ge-39` — Lean 4 Proof of $R_K(\langle 3, 4, 5 \rangle) \ge 39$ Over Every Field $K$

Machine-checked **Lean 4.36.0 / Mathlib v4.36.0** proof that the exact bilinear tensor rank of multiplying a $3 \times 4$ matrix by a $4 \times 5$ matrix satisfies

$$39 \le R_K(\langle 3, 4, 5 \rangle)$$

for **every field $K$** (no assumption on characteristic, finiteness, or algebraic closedness — including characteristic `2`).

This also proves `LeapsInBounds.MatMulRank.LowerBound 3 4 5 39` over $\mathbb{C}$ directly ([AsStated.lean](AsStated.lean), [StatementCheck.lean](StatementCheck.lean)), raising the tracked `leaps-in-bounds` lower bound for `matmul-rank-3-4-5` from **34** (Bläser 1999) to **39** (**+5**), and surpassing the previously registered Palomar bound **38** (`PALOMAR-2026-12-19-000180`).

## Theorems & Axiom Audit

Verified by [Audit.lean](Audit.lean) with zero `sorry`, zero `axiom`, and zero `native_decide` outside the Palomar Challenge stub [MM345Cert/Challenge.lean](MM345Cert/Challenge.lean):

| Theorem | File | Axioms |
|---|---|---|
| `MM345.rank_three_four_five_ge_39` | `MM345/Rank39.lean` | `[propext, Classical.choice, Quot.sound]` |
| `MatMulRank.rank_three_four_five_ge_39` | `MM345Cert/Solution.lean` | `[propext, Classical.choice, Quot.sound]` |
| `MM345.LIB.lowerBound_3_4_5_39` | `AsStated.lean` | `[propext, Classical.choice, Quot.sound]` |

## Prior Art & AI Disclosure

- **Verified dependency:** Uses `YangBounds.C425.n425_rank_ge_final` ($32 \le R_K(\langle 4, 2, 5 \rangle)$ over every field $K$) from [`Justus42/matmul-rank-n2m`](https://github.com/Justus42/matmul-rank-n2m) pinned at commit `16e2a5a5cad8e26c9f3200e93440660c2e119ca3` (`PALOMAR-2026-12-19-000180`, Apache-2.0). The 51 transitive Lean files from `lean/YangBounds/` are vendored verbatim and unmodified into `YangBounds/` (see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) and [THIRD_PARTY_YANG_BOUNDS_SHA256.txt](THIRD_PARTY_YANG_BOUNDS_SHA256.txt)) so the repository builds cleanly with only Mathlib as an external dependency (working around Palomar preflight run `50947428635`, where `bwrap` mounted `.lake/packages/yang_bounds/lean/.lake` read-only due to `subDir = "lean"`).
- **Prose prior-art citation:** Two exploratory, prose-only drafts in `Justus42/matmul-rank-n2m/erkundung/` (Dec 17–18, 2026, explicitly marked *"kein formaler Status"*, no Lean proof, not registered) state $R_K(\langle 4, 3, m \rangle) \ge 7m + 4$ for $m \ge 5$ (`n43m-n53m-alle-m` and `plus-zwei-ohne-geometrie`). We do **not** claim the inequality $39$ was never sketched in prose; this repository provides the **first machine-checked Lean 4 proof over every field and the first verified bound**.
- **Frameworks:** Adapts the conductor / symmetrizer / component-growth method of Peng–Wu (`zxcipo753/all-field-matmul-lower-bounds`) and Lovitz–Petrov (2023), with background from Yang (`arXiv:2609.14393`) and Bläser (1999).
- **AI disclosure:** Formalized with AI assistance (Antigravity / `gemini-helium-xhigh`) under direction of Pan Jinrun (`pjrpjr`). No human mathematician has reviewed the proof; correctness relies on the Lean 4.36.0 kernel (and independent kernel replays via Comparator / `con-ron` / `nanoda_bin`).

## Proof Structure

Every `.lean` file uses the Lean 4 module system (`module` header on line 1) and is under 2,350 lines (`MM345Cert/Challenge.lean` is 86 lines, importing only Mathlib):

- `MM345/Core.lean` (585 lines): `TraceAlg`, symmetries (`.transp`, `.rotate`), zero removal, `split_flattening`.
- `MM345/Generic.lean` (651 lines): `NormAlgData` normalization over algebraically closed fields.
- `MM345/Conductors.lean` (1,935 lines): conductor spaces `M, D, E, T, Z, L`, `two_conductor_bound`, `phys_bound`, `phys2_bound`, `growth_M_Z`, `rank_F`.
- `MM345/Support.lean` (777 lines): `suppTests`, `colIdeal`, `sup_lower_bound`, `sup_upper_bound`.
- `MM345/PencilVanishing.lean` (1,242 lines): `cubic_pencil_singular` and `inj_space` dimension bounds in arbitrary characteristic.
- `MM345/Component.lean` (2,312 lines): `reduced_2x2_three_plane_bound`, `line_no_test`, `plane_at_most_two`, `column_ruling`, `connected_rank1_bound`, `component_growth`.
- `MM345/Symmetrizer.lean` (935 lines): `growth_annihilates`, `growth_S0`, `sym_kernel_bound`, `finrank_T_le_four_of_z_ge_ten`, `finrank_T_le_five_of_S0_ne_bot`, `z_eq_nine_contra`.
- `MM345/Rank39.lean` (171 lines): main theorem `MM345.rank_three_four_five_ge_39`.
- `MM345Cert/{Definitions,Challenge,Solution}.lean`: Palomar Challenge/Solution pair (`comparator.json`).
- `LeapsInBounds/Statements/MatMulRank.lean`, `AsStated.lean`, `StatementCheck.lean`: exact `LeapsInBounds.MatMulRank.LowerBound 3 4 5 39` bridge.

## Reproduce

```sh
lake build
```

Tested with `leanprover/lean4:v4.36.0` and `mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## License

Apache-2.0 — see [LICENSE](LICENSE).
