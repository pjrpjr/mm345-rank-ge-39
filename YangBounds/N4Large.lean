module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.N4Relation
public import YangBounds.N4Coupling

@[expose] public section

/-!
# `⟨4,2,m⟩`, `m ≥ 10`: the branches `δ = 0` and `δ = 1`, and `R(⟨4,2,m⟩) ≥ 6m + 2`

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the bound `R(⟨4,2,m⟩) ≥ 6m + 2` for `m ≥ 10`, used by `N4Small.lean`. Needed
for the end theorems `yang_plus_one_all`, `plus_one_bundle` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-n4/N4Large.lean` (stage 4 there). Declarations that no end theorem
needs were removed in the clean-up round; sources, plans, tasks and stage names below refer to that
origin.

Source: `erkundung/n2n/chatgpt-moonshot-n4-alle-m.md`, §1 last paragraph (`s ≥ 2` for
`m ≥ 10`), §3 (exclusion of `δ = 0` by varying the maximal-rank direction), §4 (exclusion of
`δ = 1`) and §5 (end step), with the reading `erkundung/n2n/gegenlesung-n4-alle-m.md`.

## Setting

`alg` is a normalized decomposition of `⟨4,2,m⟩` with (N1) (`h1 : SN1 alg`) over an infinite
field, of length `r ≤ 6m + 1`. `D = commonKer alg`, `U = Y/D`, `f_x = fX alg x`,
`G_x = Gmap alg h1 x`, `U_* = Ustar alg h1`.

## Main results

* `n4_h_le_l_add_three_U`: `h ≤ l + 3` on `U` for every completion.
* `n4_rank_Gmap_le` ((SSk) for one direction, the step behind (Var)): for every `x ∉ K x₀`,
  `rk G_x + dim U_* + 2 rk F_x ≤ 2 dim U + 6`.
* `n4_delta_zero_false` (Moonshot §3): with `δ = 0` for some completion and `dim U_* ≥ 5`:
  contradiction. Maximality of the first rank is not needed here. The three maximal-rank directions are
  `w_1`, `w_1 + c_2 w_2`, `w_1 + c_3 w_3` with `c_2, c_3 ≠ 0` outside finite sets.
* `n4_delta_one_false` (Moonshot §4): the same with `δ = 1`, from `delta_one_false`.
* `n4_no_decomposition`: with `m ≥ 10`, `r ≤ 6m + 1` and (P5) as a hypothesis
  (`s ≥ 2 → dim U_* ≥ 5`): contradiction.
* `n4_bound_of_alpha_ne_zero`, `n4_bound_algorithm`: every decomposition of `⟨4,2,m⟩`,
  `m ≥ 10`, over any field has length at least `6m + 2`.
* `n4_rank_ge`: `6m + 2 ≤ R_K(⟨4,2,m⟩)` for `m ≥ 10` (`YangBounds.tensorRank`), one more than
  the bound `(n + 2) m + (n − 3)` of `yang_theorem_two` at `n = 4`.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace N4

open Module YangN4Haupt Rect Square
open YangN4Lemma13 (quotF)
open Lemma13Prime (sCore)
open YangN3Teil2 (removeZeroAlpha removeZeroAlpha_alpha_ne_zero removeZeroAlpha_length_le)

universe u

section Branches

variable {K : Type u} [Field K] {m r : ℕ} (alg : BilinearAlgorithm K 4 2 m r)

/-- A direction of positive star rank is not in `K x₀`. -/
theorem tail_ne_zero_of_rank_pos {x : Fin 4 → K}
    (hx : 0 < finrank K (LinearMap.range (starMap alg x))) : Fin.tail x ≠ 0 := by
  intro h
  have h0 : starMap alg x = 0 := by
    rw [starMap_eq_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : x i.succ = 0 := congrFun h i
    rw [this, zero_smul]
  rw [h0, LinearMap.range_zero, finrank_bot] at hx
  exact lt_irrefl 0 hx

/-- **`h ≤ l + 3` on `U`** for every completion (prose (1), with the invariance on passing to
`U = Y/D`). -/
theorem n4_h_le_l_add_three_U (h1 : SN1 alg) (hr : r ≤ 6 * m + 1) {w : Fin 3 → Fin 4 → K}
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K)) :
    finrank K (LinearMap.range (skewExt (sumMap fun j => fX alg (w j)))) ≤
      finrank K (LinearMap.range (sumMap fun j => fX alg (w j))) + 3 := by
  obtain ⟨hL, hH, -⟩ := n4_quotient_ranks alg hw
  have h := n4_h_le_l_add_three alg h1 hr hw
  rw [range_sumMap_starFamily alg hw, finrank_skewExt_starFamily alg hw] at h
  rw [hL, hH]
  exact h

/-- **(SSk) for one direction** (Moonshot §3, second step): for every `x ∉ K x₀`,
`rk G_x + dim U_* + 2 rk F_x ≤ 2 dim U + 6`. With `dim U = ρ = rk F_x` and `dim U_* ≥ 5` this
is `rk G_x ≤ 1` (Var). -/
theorem n4_rank_Gmap_le (h1 : SN1 alg) (hr : r ≤ 6 * m + 1) (x : Fin 4 → K)
    (hx : Fin.tail x ≠ 0) :
    finrank K (LinearMap.range (Gmap alg h1 x)) + finrank K (Ustar alg h1) +
        2 * finrank K (LinearMap.range (starMap alg x)) ≤
      2 * finrank K ((Fin m → K) ⧸ commonKer alg) + 6 := by
  obtain ⟨w, hw0, hw⟩ := exists_completion x hx
  have hb := rank_G_zero_bound (fun j => fX alg (w j)) (fun j => Gmap alg h1 (w j))
    (fun i j y => coupling alg h1 (w i) (w j) y) (n4_h_le_l_add_three_U alg h1 hr hw)
  rw [iSup_range_Gmap_completion alg h1 hw] at hb
  rw [hw0, range_fX] at hb
  exact hb

variable [Infinite K]

/-- **The exclusion of `δ = 0`** (Moonshot §3): let `(x₀, w_1, w_2, w_3)` be a completion with
`δ = 0`, `ρ = rk F_{w_1}`. Then `dim U = ρ`, and each of the three directions
`w_1`, `w_1 + c_2 w_2`, `w_1 + c_3 w_3` (with `c_2, c_3 ≠ 0` and rank at least `ρ`) has
`rk G ≤ 1` once `dim U_* ≥ 5`. Their `G`-images span `U_*`, so `dim U_* ≤ 3`. Maximality of
`ρ` is not used. -/
theorem n4_delta_zero_false (h1 : SN1 alg) (hr : r ≤ 6 * m + 1) {w : Fin 3 → Fin 4 → K}
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K))
    (hδ : sCore (fun j => starMap alg (w j)) = 0)
    (hp : 5 ≤ finrank K (Ustar alg h1)) : False := by
  -- `dim U = ρ`
  have hNU := (n4_count alg h1 hr hw).2.2.2.2
  rw [hδ] at hNU
  have hrn := LinearMap.finrank_range_add_finrank_ker (fX alg (w 0))
  rw [range_fX] at hrn
  have hk : finrank K ((Fin m → K) ⧸ commonKer alg) =
      finrank K (LinearMap.range (starMap alg (w 0))) := by omega
  have hUk := Submodule.finrank_le (Ustar alg h1)
  -- the three directions
  have hdir : ∀ x : Fin 4 → K, finrank K (LinearMap.range (starMap alg (w 0))) ≤
      finrank K (LinearMap.range (starMap alg x)) →
      finrank K (LinearMap.range (Gmap alg h1 x)) ≤ 1 := by
    intro x hx
    have hb := n4_rank_Gmap_le alg h1 hr x (tail_ne_zero_of_rank_pos alg (by omega))
    omega
  have hcomb : ∀ j : Fin 3, ∃ c : K, c ≠ 0 ∧
      finrank K (LinearMap.range (starMap alg (w 0))) ≤
        finrank K (LinearMap.range (starMap alg (w 0 + c • w j))) := by
    intro j
    obtain ⟨c, hc0, hc⟩ := exists_smul_rank_ge (starMap alg (w 0)) (starMap alg (w j))
    refine ⟨c, hc0, ?_⟩
    rw [starMap_add, starMap_smul]
    exact hc
  obtain ⟨c₂, hc₂0, hc₂⟩ := hcomb 1
  obtain ⟨c₃, hc₃0, hc₃⟩ := hcomb 2
  set S : Submodule K ((Fin m → K) ⧸ commonKer alg) :=
    LinearMap.range (Gmap alg h1 (w 0)) ⊔ LinearMap.range (Gmap alg h1 (w 0 + c₂ • w 1)) ⊔
      LinearMap.range (Gmap alg h1 (w 0 + c₃ • w 2)) with hS
  have hmemS : ∀ (j : Fin 3) (c : K), c ≠ 0 →
      LinearMap.range (Gmap alg h1 (w 0)) ≤ S →
      LinearMap.range (Gmap alg h1 (w 0 + c • w j)) ≤ S →
      LinearMap.range (Gmap alg h1 (w j)) ≤ S := by
    intro j c hc hS0 hSj
    rintro _ ⟨y, rfl⟩
    have e : Gmap alg h1 (w j) y =
        c⁻¹ • (Gmap alg h1 (w 0 + c • w j) y - Gmap alg h1 (w 0) y) := by
      rw [Gmap_add, Gmap_smul, LinearMap.add_apply, LinearMap.smul_apply, add_sub_cancel_left,
        smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [e]
    exact S.smul_mem _ (S.sub_mem (hSj ⟨y, rfl⟩) (hS0 ⟨y, rfl⟩))
  have h0S : LinearMap.range (Gmap alg h1 (w 0)) ≤ S := le_sup_left.trans le_sup_left
  have h2S : LinearMap.range (Gmap alg h1 (w 0 + c₂ • w 1)) ≤ S :=
    le_sup_right.trans le_sup_left
  have h3S : LinearMap.range (Gmap alg h1 (w 0 + c₃ • w 2)) ≤ S := le_sup_right
  have hUS : Ustar alg h1 ≤ S := by
    rw [← iSup_range_Gmap_completion alg h1 hw]
    refine iSup_le fun j => ?_
    fin_cases j
    · exact h0S
    · exact hmemS 1 c₂ hc₂0 h0S h2S
    · exact hmemS 2 c₃ hc₃0 h0S h3S
  have hS3 : finrank K S ≤ 3 := by
    have e1 := Submodule.finrank_add_le_finrank_add_finrank
      (LinearMap.range (Gmap alg h1 (w 0)) ⊔ LinearMap.range (Gmap alg h1 (w 0 + c₂ • w 1)))
      (LinearMap.range (Gmap alg h1 (w 0 + c₃ • w 2)))
    have e2 := Submodule.finrank_add_le_finrank_add_finrank
      (LinearMap.range (Gmap alg h1 (w 0))) (LinearMap.range (Gmap alg h1 (w 0 + c₂ • w 1)))
    have d1 := hdir (w 0) le_rfl
    have d2 := hdir _ hc₂
    have d3 := hdir _ hc₃
    rw [hS]
    omega
  have := Submodule.finrank_mono hUS
  omega

/-- **The exclusion of `δ = 1`** (Moonshot §4) for a completion with maximal `rk F_{w_1}`. -/
theorem n4_delta_one_false (h1 : SN1 alg) (hr : r ≤ 6 * m + 1) {w : Fin 3 → Fin 4 → K}
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K))
    (hmax : ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
      finrank K (LinearMap.range (starMap alg (w 0))))
    (hδ : sCore (fun j => starMap alg (w j)) = 1)
    (hp : 5 ≤ finrank K (Ustar alg h1)) : False := by
  obtain ⟨-, -, -, hsc, hker, -, -⟩ := n4_quotient_ranks alg hw
  refine delta_one_false (f := fun j => fX alg (w j)) (rkComb_fXFamily_le hmax)
    (fun j => Gmap alg h1 (w j)) (fun i j y => coupling alg h1 (w i) (w j) y) hker
    (hsc.trans hδ) (n4_h_le_l_add_three_U alg h1 hr hw) ?_
  rw [iSup_range_Gmap_completion alg h1 hw]
  exact hp

/-- **No decomposition of length `≤ 6m + 1` for `m ≥ 10`** (Moonshot §§1, 3–5), relative to
(P5): over an infinite field, for a normalized decomposition with (N1) and `r ≤ 6m + 1`, if
`s ≥ 2` gives `dim U_* ≥ 5`, then `m ≥ 10` is impossible. -/
theorem n4_no_decomposition (h1 : SN1 alg) (hr : r ≤ 6 * m + 1) (hm : 10 ≤ m)
    (hP5 : 2 ≤ finrank K (commonKer alg) → 5 ≤ finrank K (Ustar alg h1)) : False := by
  obtain ⟨w, hw, hmax⟩ := exists_maxRank_completion alg
  have hδ := n4_delta_le_one hmax h1 hr hw
  obtain ⟨hc1, hc2, -, hc4, -⟩ := n4_count alg h1 hr hw
  -- `s ≥ 2` (Moonshot §1: `s ≥ (2m − 11)/3 ≥ 3`)
  have hs : 2 ≤ finrank K (commonKer alg) := by
    beta_reduce at hc1 hc2 hc4 hδ
    generalize sCore (fun j => starMap alg (w j)) = δ at hc1 hc4 hδ
    omega
  have hp := hP5 hs
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hδ with h0 | h1'
  · exact n4_delta_zero_false alg h1 hr hw h0 hp
  · exact n4_delta_one_false alg h1 hr hw hmax h1' hp

end Branches

/-! ## The end step -/

section End

variable {K : Type u} [Field K] {m r : ℕ}

/-- For `m ≥ 10`: a decomposition of `⟨4,2,m⟩` without zero forms `α_t` has length at least
`6m + 2`, by `n4_no_decomposition` at the generic normal form with (P5) from `n4_P5`. -/
theorem n4_bound_of_alpha_ne_zero (alg : BilinearAlgorithm K 4 2 m r)
    (hα : ∀ t, alg.alpha t ≠ 0) (hm : 10 ≤ m) : 6 * m + 2 ≤ r := by
  by_contra hlt
  exact n4_no_decomposition (genAlgR alg) (genSN1R alg hα) (by omega) hm
    (fun hs => n4_P5 alg hα hs)

/-- **Lower bound for every decomposition.** For every field `K` and `m ≥ 10`, every
decomposition of `⟨4,2,m⟩` has length at least `6m + 2`. -/
theorem n4_bound_algorithm (alg : BilinearAlgorithm K 4 2 m r) (hm : 10 ≤ m) :
    6 * m + 2 ≤ r :=
  (n4_bound_of_alpha_ne_zero (removeZeroAlpha alg) (removeZeroAlpha_alpha_ne_zero alg) hm).trans
    (removeZeroAlpha_length_le alg)

/-- **Main theorem of this stage.** For every field `K` and `m ≥ 10`:
`6m + 2 ≤ R_K(⟨4,2,m⟩)`. -/
theorem n4_rank_ge (K : Type u) [Field K] (m : ℕ) (hm : 10 ≤ m) :
    6 * m + 2 ≤ tensorRank K 4 2 m :=
  le_tensorRank_iff.mpr fun _ alg => n4_bound_algorithm alg hm

end End

end N4
end YangBounds

#print axioms YangBounds.N4.tail_ne_zero_of_rank_pos
#print axioms YangBounds.N4.n4_h_le_l_add_three_U
#print axioms YangBounds.N4.n4_rank_Gmap_le
#print axioms YangBounds.N4.n4_delta_zero_false
#print axioms YangBounds.N4.n4_delta_one_false
#print axioms YangBounds.N4.n4_no_decomposition
#print axioms YangBounds.N4.n4_bound_of_alpha_ne_zero
#print axioms YangBounds.N4.n4_bound_algorithm
#print axioms YangBounds.N4.n4_rank_ge
