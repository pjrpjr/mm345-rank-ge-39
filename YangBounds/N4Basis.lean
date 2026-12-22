module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.N4Barrier
public import YangBounds.Lemma13Prime

@[expose] public section

/-!
# `⟨4,2,m⟩`: star maps `F_x` and bases of `X` with fixed `x₀`

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: star maps and bases of `X` for `⟨4,2,m⟩`; also used by `PlusOneBasis.lean`.
Needed for the end theorems `yang_plus_one_all`, `stapleton_plus_one_all`, `plus_one_bundle`,
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-n4/N4Basis.lean` (stage 2 there). Declarations that no end theorem
needs were removed in the clean-up round; sources, plans, tasks and stage names below refer to that
origin.

Source: the proof proposal `erkundung/n2n/chatgpt-n4-beweisfassung.md`, §2.1 (the star maps
`F_x`, the completion of `x₀` to a basis `x₀, x₁, …, x_d`) and §2.2 (the ranks `l`, `h`);
`erkundung/n2n/chatgpt-moonshot-n4-alle-m.md`, §3, second step (invariance of `l` and `h` under
a change of the completion).

## Setting

The normalized decomposition `alg` (over any field `K`) has `x₀ = e₀`. For every `x ∈ X = K^{d+1}`
the star map is `F_x(y) = [a(x) ⊙ b(y)] ∈ Q = F^r / J` (`starMap alg x`). It is linear in `x`
and vanishes at `x₀`, so `F_x = ∑_i x_{i+1} F_i` with `F_i = Fq alg i`.

A completion of `x₀` to a basis is a family `w : Fin d → X` with `(x₀, w_1, …, w_d)` linearly
independent (`Fin.cons (Pi.single 0 1) w`). Its star maps are `F_{w_j} = ∑_i ξ_{j,i} F_i` with
`ξ = tailMat w`, and `(x₀, w)` is a basis iff `ξ` is invertible (`linearIndependent_cons_iff`).

## Main results

* `starMap_eq_sum`, `starMap_apply`: `F_x = ∑ x_{i+1} F_i` and `F_x(y) = [a(x) ⊙ b(y)]`.
* `starFamily_eq_mixF`: the star maps of a completion are `mixF (tailMat w) (Fq alg)`.
* `range_sumMap_starFamily`, `finrank_skewExt_starFamily`: `im L` and `rk H` do not depend on
  the completion (Moonshot §3: "Auch l, h bleiben invariant"); in general
  `range_sumMap_mixF_eq`, `finrank_range_skewExt_mixF_eq` for every invertible matrix.
* `iInf_ker_starFamily`, `commonKer_eq_iInf_starMap`: `D` does not depend on the completion,
  and `D = ⋂_x ker F_x`.
* `isGreatest_starRank_iff`: `ρ = max_x rk F_x` is the `ρ` of `YangN4Haupt` (`rkComb`).
* `exists_completion`: every `x ∉ K x₀` is the first vector of some completion (Moonshot §3:
  "Wähle eine solche Richtung x als neue erste Sternrichtung").
* `ineq1_starFamily`, `n4_h_le_l_add_three`: Yang's (1) in every completion, for `n = 4` in the
  form `h ≤ l + 3` (with `r ≤ 6m + 1`).
-/

namespace YangBounds
namespace N4

open Module YangN4Haupt Matrix Rect Square
open YangN4Lemma13 (mixF mixF_apply mixF_mixF range_sumMap_mixF_le finrank_range_skewExt_mixF_le
  rowMatrix rowMatrix_isUnit)

universe u v w

/-! ## Invariance of `im L`, `rk H`, the common kernel and `ρ` under an invertible matrix -/

section Invariance

variable {K : Type u} [Field K] {U : Type v} [AddCommGroup U] [Module K U]
  {Q : Type w} [AddCommGroup Q] [Module K Q] {d : ℕ}

/-- `YangN4Lemma13` has its own copies of `sumMap` and `skewExt`, with the same bodies as in
`YangN4Haupt`. -/
theorem sumMap_l13 (F : Fin d → U →ₗ[K] Q) : YangN4Lemma13.sumMap F = sumMap F := rfl

theorem range_skewExt_l13 (F : Fin d → U →ₗ[K] Q) :
    LinearMap.range (YangN4Lemma13.skewExt (YangN4Lemma13.sumMap F)) =
      LinearMap.range (skewExt (sumMap F)) := by
  ext z
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.1, c.2⟩, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.1, c.2⟩, rfl⟩

theorem range_sumMap_mixF_eq {ξ : Matrix (Fin d) (Fin d) K} (hξ : IsUnit ξ.det)
    (F : Fin d → U →ₗ[K] Q) :
    LinearMap.range (sumMap (mixF ξ F)) = LinearMap.range (sumMap F) := by
  rw [← sumMap_l13, ← sumMap_l13]
  refine le_antisymm (range_sumMap_mixF_le ξ F) ?_
  have := range_sumMap_mixF_le ξ⁻¹ (mixF ξ F)
  rwa [mixF_mixF (Matrix.nonsing_inv_mul _ hξ)] at this

theorem finrank_range_skewExt_mixF_eq [FiniteDimensional K Q] {ξ : Matrix (Fin d) (Fin d) K}
    (hξ : IsUnit ξ.det) (F : Fin d → U →ₗ[K] Q) :
    finrank K (LinearMap.range (skewExt (sumMap (mixF ξ F)))) =
      finrank K (LinearMap.range (skewExt (sumMap F))) := by
  rw [← range_skewExt_l13, ← range_skewExt_l13]
  refine le_antisymm (finrank_range_skewExt_mixF_le (Matrix.mul_nonsing_inv _ hξ) F) ?_
  have := finrank_range_skewExt_mixF_le (Matrix.nonsing_inv_mul _ hξ) (mixF ξ F)
  rw [mixF_mixF (Matrix.nonsing_inv_mul _ hξ)] at this
  exact this

theorem iInf_ker_le_iInf_ker_mixF (ξ : Matrix (Fin d) (Fin d) K) (F : Fin d → U →ₗ[K] Q) :
    (⨅ i, LinearMap.ker (F i)) ≤ ⨅ i, LinearMap.ker (mixF ξ F i) := by
  intro x hx
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
  intro i
  simp [mixF_apply, hx]

theorem iInf_ker_mixF_eq {ξ : Matrix (Fin d) (Fin d) K} (hξ : IsUnit ξ.det)
    (F : Fin d → U →ₗ[K] Q) :
    (⨅ i, LinearMap.ker (mixF ξ F i)) = ⨅ i, LinearMap.ker (F i) := by
  refine le_antisymm ?_ (iInf_ker_le_iInf_ker_mixF ξ F)
  have := iInf_ker_le_iInf_ker_mixF ξ⁻¹ (mixF ξ F)
  rwa [mixF_mixF (Matrix.nonsing_inv_mul _ hξ)] at this

end Invariance

/-! ## Star maps of the normalized decomposition -/

section Star

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- **The star map** `F_x : Y → Q`, `F_x(y) = [a(x) ⊙ b(y)]` (prose §2.1). -/
noncomputable def starMap (x : Fin (d + 1) → K) : (Fin m → K) →ₗ[K] (Fin r → K) ⧸ J alg :=
  ∑ i, x i • (π alg ∘ₗ φ alg i)

theorem starMap_eq_sum (x : Fin (d + 1) → K) : starMap alg x = ∑ i : Fin d, x i.succ • Fq alg i := by
  rw [starMap, Fin.sum_univ_succ]
  have h0 : π alg ∘ₗ φ alg 0 = 0 := LinearMap.ext fun y => π_φ0 alg y
  rw [h0, smul_zero, zero_add]
  rfl

/-- `F_x(y) = [a(x) ⊙ b(y)]` with `a_t(x) = aform alg t x`. -/
theorem starMap_apply (x : Fin (d + 1) → K) (y : Fin m → K) :
    starMap alg x y = π alg (fun t => aform alg t x * alg.beta t (emb y)) := by
  have h : (fun t => aform alg t x * alg.beta t (emb y)) = ∑ i, x i • φ alg i y := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ_apply_apply_R, aform_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, map_sum]
  simp only [starMap, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]

theorem starMap_add (x x' : Fin (d + 1) → K) :
    starMap alg (x + x') = starMap alg x + starMap alg x' := by
  simp only [starMap_eq_sum, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem starMap_smul (c : K) (x : Fin (d + 1) → K) :
    starMap alg (c • x) = c • starMap alg x := by
  simp only [starMap_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- `F_{x₀} = 0`. -/
theorem starMap_single_zero : starMap alg (Pi.single 0 1) = 0 := by
  rw [starMap_eq_sum]
  simp [Fin.succ_ne_zero]

theorem starMap_single_succ (i : Fin d) : starMap alg (Pi.single i.succ 1) = Fq alg i := by
  classical
  rw [starMap_eq_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- `D = ⋂_x ker F_x`: the common kernel does not depend on a basis. -/
theorem commonKer_eq_iInf_starMap : commonKer alg = ⨅ x, LinearMap.ker (starMap alg x) := by
  refine le_antisymm ?_ ?_
  · intro y hy
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hy ⊢
    intro x
    rw [starMap_eq_sum]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [(mem_commonKer alg).mp hy i, smul_zero]
  · intro y hy
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hy
    refine (mem_commonKer alg).mpr fun i => ?_
    rw [← starMap_single_succ]
    exact hy _

/-- `rk F_x = rkComb (Fq alg) (x_1, …, x_d)`. -/
theorem finrank_starMap (x : Fin (d + 1) → K) :
    finrank K (LinearMap.range (starMap alg x)) = rkComb (Fq alg) (Fin.tail x) := by
  rw [starMap_eq_sum, rkComb]
  rfl

/-- `ρ = max_x rk F_x` is the maximum of `rkComb (Fq alg)` (the `ρ` of `YangN4Haupt`). -/
theorem isGreatest_starRank_iff (ρ : ℕ) :
    IsGreatest (Set.range fun x => finrank K (LinearMap.range (starMap alg x))) ρ ↔
      IsGreatest (Set.range (rkComb (Fq alg))) ρ := by
  have h : (Set.range fun x => finrank K (LinearMap.range (starMap alg x))) =
      Set.range (rkComb (Fq alg)) := by
    ext n
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Fin.tail x, (finrank_starMap alg x).symm⟩
    · rintro ⟨γ, rfl⟩
      refine ⟨Fin.cons 0 γ, ?_⟩
      show finrank K (LinearMap.range (starMap alg (Fin.cons 0 γ))) = _
      rw [finrank_starMap, Fin.tail_cons]
  rw [h]

end Star

/-! ## Completions of `x₀` to a basis -/

section Completion

variable {K : Type u} [Field K] {d : ℕ}

/-- The matrix `ξ_{j,i} = (w_j)_{i+1}` of a family `w : Fin d → X`. -/
def tailMat (w : Fin d → Fin (d + 1) → K) : Matrix (Fin d) (Fin d) K :=
  fun j i => w j i.succ

/-- `(x₀, w_1, …, w_d)` is a basis of `X` iff `ξ = tailMat w` is invertible. -/
theorem linearIndependent_cons_iff (w : Fin d → Fin (d + 1) → K) :
    LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin (d + 1) → Fin (d + 1) → K) ↔
      IsUnit (tailMat w).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_injective_iff_isUnit,
    Fintype.linearIndependent_iff]
  have hvm : ∀ (g : Fin d → K) (i : Fin d), Matrix.vecMul g (tailMat w) i = ∑ j, g j * w j i.succ :=
    fun g i => rfl
  constructor
  · intro h
    suffices hz : ∀ g : Fin d → K, Matrix.vecMul g (tailMat w) = 0 → g = 0 by
      intro g g' hgg'
      have := hz (g - g') (by rw [Matrix.sub_vecMul]; exact sub_eq_zero.mpr hgg')
      exact sub_eq_zero.mp this
    intro g hg
    have hg' : ∀ i : Fin d, ∑ j, g j * w j i.succ = 0 := fun i => by
      rw [← hvm]
      exact congrFun hg i
    set c : K := ∑ j, g j * w j 0
    have hsum : ∑ k, (Fin.cons (-c) g : Fin (d + 1) → K) k •
        (Fin.cons (Pi.single 0 1) w : Fin (d + 1) → Fin (d + 1) → K) k = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      funext a
      refine Fin.cases ?_ (fun i => ?_) a
      · simp [c, Finset.sum_apply]
      · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply]
        rw [hg' i]
        simp [Fin.succ_ne_zero]
    funext j
    have := h _ hsum j.succ
    simpa using this
  · intro h g hg
    have hinj : Function.Injective (Matrix.vecMul · (tailMat w)) := h
    have htail : Fin.tail g = 0 := by
      apply hinj
      show Matrix.vecMul (Fin.tail g) (tailMat w) = Matrix.vecMul 0 (tailMat w)
      rw [Matrix.zero_vecMul]
      funext i
      rw [hvm]
      have := congrFun hg i.succ
      rw [Fin.sum_univ_succ] at this
      simpa [Fin.tail, Finset.sum_apply, Fin.succ_ne_zero] using this
    have h0 : g 0 = 0 := by
      have := congrFun hg 0
      rw [Fin.sum_univ_succ] at this
      have htail' : ∀ j : Fin d, g j.succ = 0 := fun j => congrFun htail j
      simpa [Finset.sum_apply, htail'] using this
    intro k
    refine Fin.cases h0 (fun j => congrFun htail j) k

end Completion

section StarFamily

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- The star maps `F_{w_1}, …, F_{w_d}` of a completion are `ξ F` with `ξ = tailMat w`. -/
theorem starFamily_eq_mixF (w : Fin d → Fin (d + 1) → K) :
    (fun j => starMap alg (w j)) = mixF (tailMat w) (Fq alg) := by
  funext j
  rw [starMap_eq_sum]
  rfl

variable {w : Fin d → Fin (d + 1) → K}

/-- **`im L` does not depend on the completion** (Moonshot §3, second step, for `l`). -/
theorem range_sumMap_starFamily
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin (d + 1) → Fin (d + 1) → K)) :
    LinearMap.range (sumMap fun j => starMap alg (w j)) = LinearMap.range (Lq alg) := by
  rw [starFamily_eq_mixF, Lq_eq_sumMap]
  exact range_sumMap_mixF_eq ((linearIndependent_cons_iff w).mp hw) _

/-- **`rk H` does not depend on the completion** (Moonshot §3, second step, for `h`). -/
theorem finrank_skewExt_starFamily
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin (d + 1) → Fin (d + 1) → K)) :
    finrank K (LinearMap.range (skewExt (sumMap fun j => starMap alg (w j)))) =
      finrank K (LinearMap.range (Hq alg)) := by
  rw [starFamily_eq_mixF, Hq, Lq_eq_sumMap]
  exact finrank_range_skewExt_mixF_eq ((linearIndependent_cons_iff w).mp hw) _

/-- **`D` does not depend on the completion.** -/
theorem iInf_ker_starFamily
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin (d + 1) → Fin (d + 1) → K)) :
    (⨅ j, LinearMap.ker (starMap alg (w j))) = commonKer alg := by
  have h := iInf_ker_mixF_eq ((linearIndependent_cons_iff w).mp hw) (Fq alg)
  rw [← starFamily_eq_mixF] at h
  exact h

/-- **Yang's (1) in every completion:** `d·m + h ≤ l + d·dim Q`. -/
theorem ineq1_starFamily (h1 : SN1 alg)
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin (d + 1) → Fin (d + 1) → K)) :
    d * m + finrank K (LinearMap.range (skewExt (sumMap fun j => starMap alg (w j)))) ≤
      finrank K (LinearMap.range (sumMap fun j => starMap alg (w j))) +
        d * finrank K (Kbar alg) := by
  rw [finrank_skewExt_starFamily alg hw, range_sumMap_starFamily alg hw]
  exact ineq1 alg h1

end StarFamily

/-! ## Every direction outside `K x₀` starts a completion -/

section Exists

variable {K : Type u} [Field K] {e : ℕ}

/-- **Choice of a basis with fixed `x₀` and prescribed first vector** (Moonshot §3, second
step: "Wähle eine solche Richtung x als neue erste Sternrichtung und zwei weitere
Ergänzungsrichtungen"): if `x ∉ K x₀`, there is a completion `w` with `w 0 = x`. -/
theorem exists_completion (x : Fin (e + 2) → K) (hx : Fin.tail x ≠ 0) :
    ∃ w : Fin (e + 1) → Fin (e + 2) → K, w 0 = x ∧
      LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin (e + 2) → Fin (e + 2) → K) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, Fin.tail x k ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  let w : Fin (e + 1) → Fin (e + 2) → K := fun j =>
    Fin.cons (if j = 0 then x 0 else 0) (rowMatrix (Fin.tail x) k j)
  have hT : tailMat w = rowMatrix (Fin.tail x) k := by
    funext j i
    simp [tailMat, w]
  refine ⟨w, ?_, ?_⟩
  · have h0 : rowMatrix (Fin.tail x) k 0 = Fin.tail x := by
      funext i
      simp [rowMatrix]
    simp only [w, ↓reduceIte, h0, Fin.cons_self_tail]
  · rw [linearIndependent_cons_iff, hT]
    exact rowMatrix_isUnit _ hk

end Exists

/-! ## The case `n = 4`: `h ≤ l + 3` in every completion -/

section N4

variable {K : Type u} [Field K] {m r : ℕ}

/-- **(1) for `n = 4` in every completion**: with `r ≤ 6m + 1`, `h ≤ l + 3`. -/
theorem n4_h_le_l_add_three (alg : BilinearAlgorithm K 4 2 m r) (h1 : SN1 alg)
    (hr : r ≤ 6 * m + 1) {w : Fin 3 → Fin 4 → K}
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K)) :
    finrank K (LinearMap.range (skewExt (sumMap fun j => starMap alg (w j)))) ≤
      finrank K (LinearMap.range (sumMap fun j => starMap alg (w j))) + 3 := by
  have h := ineq1_starFamily alg h1 hw
  have hK := finrank_Kbar alg h1
  omega

end N4

end N4
end YangBounds

#print axioms YangBounds.N4.range_sumMap_mixF_eq
#print axioms YangBounds.N4.finrank_range_skewExt_mixF_eq
#print axioms YangBounds.N4.iInf_ker_mixF_eq
#print axioms YangBounds.N4.starMap_apply
#print axioms YangBounds.N4.commonKer_eq_iInf_starMap
#print axioms YangBounds.N4.isGreatest_starRank_iff
#print axioms YangBounds.N4.linearIndependent_cons_iff
#print axioms YangBounds.N4.range_sumMap_starFamily
#print axioms YangBounds.N4.finrank_skewExt_starFamily
#print axioms YangBounds.N4.iInf_ker_starFamily
#print axioms YangBounds.N4.ineq1_starFamily
#print axioms YangBounds.N4.exists_completion
#print axioms YangBounds.N4.n4_h_le_l_add_three
