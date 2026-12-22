module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.YangN4Haupt
public import YangBounds.Lemma13Prime

@[expose] public section

/-!
# Rectangular formats `⟨n,2,m⟩`, `m ≥ n ≥ 5`: the equality step forces a common kernel

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the equality step for `⟨n,2,m⟩`, the first step of `RectFamily.lean`. Needed
for the end theorems `yang_plus_one_all`, `plus_one_bundle` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-rechteck/RectEquality.lean` (stage 1 there). Declarations that no
end theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below
refer to that origin.

Source: the proof proposal `erkundung/n2n/chatgpt-rechteck-dreierkette.md`, §1 (“Gleichheit im
rechteckigen Rangbudget”), in particular (1)–(5). The file follows
`paket-quadrat/SquareEquality.lean`; the only change is the column number `m` in place of
`n = d + 1`.

## Setting

`n = d + 1` throughout, as in `YangN4Haupt.lean`. A normalized decomposition is
`alg : BilinearAlgorithm K (d + 1) 2 m r` with (N1) `SN1` and (N2) `SN2`. The hypothetical length
is `r ≤ (n + 2) m + n − 3`, in Lean `r + 3 ≤ (d + 3) * m + (d + 1)`.

## Main results

* `arith_rect`: the integer computation of prose §1.3 (the bound `h − l ≤ (n−1)(n−3)` does not
  depend on `m`).
* `exists_common_kernel_rect`: if `n = d + 1 ≥ 5`, `m ≥ n` and `r ≤ (n+2)m + n − 3`, the maps
  `F_1, …, F_d` vanish on a subspace `N` of `K^m` of dimension at least `m − d = m − n + 1`
  (prose (5)).

## Ingredients (all from `lean/YangBounds/`, unchanged)

* Yang's inequality (1): `YangN4Haupt.ineq1`, with `dim Q` from `YangN4Haupt.finrank_Kbar`;
* Lemma 8′ and Lemma 14 (`m ≥ d`): `YangN4Haupt.lemma8'`, `YangN4Haupt.lemma14`;
* the star estimate (3): `Lemma13Prime.lemma13Prime` with `e = d − 2`, `δ` = `Lemma13Prime.sDim`.

## Deviation from the prose

As in the square package, Lemma 8′ (`l ≥ d`) takes the place of `l ≥ ρ`, and the case
`r < (n+2)m + n − 3` is contradictory in the same computation, so Yang's Theorem 2 is not used.
The prose states `dim N = m − n + 1`; only the lower bound is proved and needed.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace Rect

open Module YangN4Haupt

universe u

/-- **The equality step in integers** (prose §1.3, with `n = d + 1`). The hypotheses are:
`dim Q + (d+2) m = r` (`finrank_Kbar`), `r ≤ (n+2)m + n − 3`, inequality (1) (`ineq1`),
Lemma 13′ with `s = δ` (`lemma13Prime`), Lemma 8′ and Lemma 14. For `d ≥ 4` they force
`s = 0` and `ρ = d`, whatever `m` is. -/
theorem arith_rect (d m q ρ rL rH s r : ℕ) (hd : 4 ≤ d)
    (hq : q + (d + 2) * m = r) (hr : r + 3 ≤ (d + 3) * m + (d + 1))
    (hI : d * m + rH ≤ rL + d * q)
    (h13 : d * ρ + 2 * s + (d - 2) * rL ≤ 2 * rH)
    (h8 : d ≤ rL) (h14 : d ≤ ρ) : s = 0 ∧ ρ = d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 4 := ⟨d - 4, by omega⟩
  have hsub : e + 4 - 2 = e + 2 := by omega
  rw [hsub] at h13
  obtain ⟨a, rfl⟩ : ∃ a, ρ = e + 4 + a := ⟨ρ - (e + 4), by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, rL = e + 4 + b := ⟨rL - (e + 4), by omega⟩
  -- `dim Q ≤ m + d − 2`
  have hq' : q ≤ m + e + 2 := by nlinarith
  have F1 : (e + 4) * q ≤ (e + 4) * (m + e + 2) := Nat.mul_le_mul_left _ hq'
  have F2 : 0 ≤ e * b := Nat.zero_le _
  have F3 : 0 ≤ e * a := Nat.zero_le _
  have key : 4 * a + 2 * s ≤ 0 := by nlinarith
  omega

/-- **Common kernel** (prose §1.3, (5)). For a normalized decomposition of `⟨n,2,m⟩`,
`n = d + 1 ≥ 5`, `m ≥ n`, of length `r ≤ (n+2)m + n − 3`, the maps `F_1, …, F_d` (`Fq alg`)
vanish on a subspace `N` with `dim N ≥ m − d`. -/
theorem exists_common_kernel_rect {K : Type u} [Field K] {d m r : ℕ}
    (alg : BilinearAlgorithm K (d + 1) 2 m r) (h1 : SN1 alg) (h2 : SN2 alg)
    (hd : 4 ≤ d) (hm : d + 1 ≤ m) (hr : r + 3 ≤ (d + 3) * m + (d + 1)) :
    ∃ N : Submodule K (Fin m → K), m ≤ finrank K N + d ∧ ∀ y ∈ N, ∀ i, Fq alg i y = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_isGreatest_rkComb (Fq alg)
  obtain ⟨γ, hγ⟩ := hρ.1
  have hq := finrank_Kbar alg h1
  have hI := ineq1 alg h1
  have h8 := lemma8' alg h1 h2 (by omega)
  have h14 := lemma14 alg h1 h2 (by omega) hρ
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  -- Lemma 13′ with `e + 2 = d` maps; `skewExt`, `sumMap` of `YangN4Lemma13` and of
  -- `YangN4Haupt` agree definitionally (as in `SatzA444.sDim_table`)
  have h13 : (e + 2) * ρ + 2 * Lemma13Prime.sDim (∑ i, γ i • Fq alg i) (Fq alg) +
      e * finrank K (LinearMap.range (Lq alg)) ≤ 2 * finrank K (LinearMap.range (Hq alg)) :=
    Lemma13Prime.lemma13Prime (e := e) (Fq alg) ρ hρ γ hγ
  have hsub : e + 2 - 2 = e := by omega
  obtain ⟨hs, hρd⟩ := arith_rect (e + 2) m _ ρ _ _ _ r (by omega) hq hr hI
    (by rw [hsub]; exact h13) h8 h14
  set G := ∑ i, γ i • Fq alg i with hGdef
  have hG : finrank K (LinearMap.range G) = ρ := hγ
  refine ⟨LinearMap.ker G, ?_, fun y hy i => ?_⟩
  · have h := LinearMap.finrank_range_add_finrank_ker G
    rw [hG, Module.finrank_fin_fun] at h
    omega
  · have hbot : (⨆ i, (LinearMap.ker G).map (Fq alg i) : Submodule K _) = ⊥ :=
      Submodule.finrank_eq_zero.mp hs
    have hmem : Fq alg i y ∈ (⨆ i, (LinearMap.ker G).map (Fq alg i) : Submodule K _) :=
      (le_iSup (fun i => (LinearMap.ker G).map (Fq alg i)) i) ⟨y, hy, rfl⟩
    rw [hbot] at hmem
    exact (Submodule.mem_bot K).mp hmem

end Rect
end YangBounds

/-! ## Axiom check (output appears in the build log)

Expected for each: `[propext, Classical.choice, Quot.sound]`. -/

#print axioms YangBounds.Rect.arith_rect
#print axioms YangBounds.Rect.exists_common_kernel_rect
