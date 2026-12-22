module

public import YangBounds.YangN4Haupt
public import YangBounds.Lemma13Prime

@[expose] public section

/-!
# Square formats `⟨n,2,n⟩`, `n ≥ 5`: the equality step forces a common kernel

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the equality step for `⟨n,2,n⟩`: a decomposition of length at most `n² + 3n −
3` has a common kernel; first step of the square case. Needed for the end theorems
`yang_plus_one_all`, `plus_one_bundle` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-quadrat/SquareEquality.lean` (stage 1 there). Declarations that no
end theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below
refer to that origin.

Source: the proof proposal `erkundung/n2n/chatgpt-allgemeiner-gemeinsamer-kern.md`, §1
(“Sternabschätzung und Gleichheit”), and the building plan `erkundung/n2n/claude/lean-bauplan.md`,
§3.1.

## Setting

`n = d + 1` throughout, as in `YangN4Haupt.lean`. A normalized decomposition is
`alg : BilinearAlgorithm K (d + 1) 2 (d + 1) r` with (N1) `SN1` and (N2) `SN2`; the objects
`Fq`, `Lq`, `Hq`, `Kbar` are those of `YangN4Haupt.lean`. No algebraic closure is used.

## Main results

* `arith_square`: the integer computation of prose §1.4.
* `exists_common_kernel`: if `n = d + 1 ≥ 5` and `r ≤ n² + 3n − 3`, the maps `F_1, …, F_d`
  have a common kernel vector `y ≠ 0` (prose (6)).

## Ingredients (all from `lean/YangBounds/`, unchanged)

* Yang's inequality (1): `YangN4Haupt.ineq1`, with `dim Q` from `YangN4Haupt.finrank_Kbar`;
* Lemma 8′ (`rk L ≥ d`) and Lemma 14 (`ρ ≥ d`): `YangN4Haupt.lemma8'`, `YangN4Haupt.lemma14`;
* the star estimate (4) of the prose: `Lemma13Prime.lemma13Prime` with `e = d − 2` maps
  beyond the first, where `δ` of the prose is `Lemma13Prime.sDim`;
* the common kernel from `s = 0`: `Lemma13Prime.exists_common_kernel_of_sDim_eq_zero`.

## Deviation from the prose

The prose closes the estimate with `l ≥ ρ`; here Lemma 8′ (`l ≥ d`) takes that place, as in
`YangN4Haupt.arith_ge5`. The conclusion is the same. The case `r < n² + 3n − 3` is
contradictory in the same computation, so Yang's Theorem 2 is not used.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace Square

open Module YangN4Haupt

universe u

/-- **The equality step in integers** (prose §1.4, with `n = d + 1`). The hypotheses are:
`dim Q + (d+2)(d+1) = r` (`finrank_Kbar`), `r ≤ n² + 3n − 3`, inequality (1)
(`ineq1`), Lemma 13′ with `s = δ` (`lemma13Prime`), Lemma 8′ and Lemma 14. For `d ≥ 4` they
force `s = 0` and `ρ = d`. -/
theorem arith_square (d q ρ rL rH s r : ℕ) (hd : 4 ≤ d)
    (hq : q + (d + 2) * (d + 1) = r) (hr : r + 3 ≤ (d + 1) * (d + 1) + 3 * (d + 1))
    (hI : d * (d + 1) + rH ≤ rL + d * q)
    (h13 : d * ρ + 2 * s + (d - 2) * rL ≤ 2 * rH)
    (h8 : d ≤ rL) (h14 : d ≤ ρ) : s = 0 ∧ ρ = d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 4 := ⟨d - 4, by omega⟩
  have hsub : e + 4 - 2 = e + 2 := by omega
  rw [hsub] at h13
  obtain ⟨a, rfl⟩ : ∃ a, ρ = e + 4 + a := ⟨ρ - (e + 4), by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, rL = e + 4 + b := ⟨rL - (e + 4), by omega⟩
  -- `dim Q ≤ 2d − 1`
  have hq' : q ≤ 2 * e + 7 := by nlinarith
  have F1 : (e + 4) * q ≤ (e + 4) * (2 * e + 7) := Nat.mul_le_mul_left _ hq'
  have F2 : 0 ≤ e * b := Nat.zero_le _
  have F3 : 0 ≤ e * a := Nat.zero_le _
  have key : 4 * a + 2 * s ≤ 0 := by nlinarith
  omega

/-- **Common kernel** (prose §1.4, (6)). For a normalized decomposition of `⟨n,2,n⟩`,
`n = d + 1 ≥ 5`, of length `r ≤ n² + 3n − 3`, the maps `F_1, …, F_d` (`Fq alg`) have a common
kernel vector `y ≠ 0`. -/
theorem exists_common_kernel {K : Type u} [Field K] {d r : ℕ}
    (alg : BilinearAlgorithm K (d + 1) 2 (d + 1) r) (h1 : SN1 alg) (h2 : SN2 alg)
    (hd : 4 ≤ d) (hr : r + 3 ≤ (d + 1) * (d + 1) + 3 * (d + 1)) :
    ∃ y : Fin (d + 1) → K, y ≠ 0 ∧ ∀ i, Fq alg i y = 0 := by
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
  obtain ⟨hs, hρd⟩ := arith_square (e + 2) _ ρ _ _ _ r (by omega) hq hr hI
    (by rw [hsub]; exact h13) h8 h14
  refine Lemma13Prime.exists_common_kernel_of_sDim_eq_zero _ _ ?_ hs
  have hG : finrank K (LinearMap.range (∑ i, γ i • Fq alg i)) = ρ := hγ
  rw [hG, Module.finrank_fin_fun]
  omega

end Square
end YangBounds
