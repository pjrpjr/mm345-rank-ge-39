module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.SquareGeneric
public import YangBounds.RectKern
public import YangBounds.RectFamily

@[expose] public section

/-!
# Rectangular formats `⟨n,2,m⟩`: the generic point with `m` columns

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the generic point with `m` columns; with `RectFamily.lean` it gives the
rectangular end step and the generic objects of `N4Quadric.lean`. Needed for the end theorems
`yang_plus_one_all`, `plus_one_bundle`, `rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-rechteck/RectGeneric.lean` (stage 1 there). Declarations that no
end theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below
refer to that origin.

Sources: the proof proposal `erkundung/n2n/chatgpt-rechteck-dreierkette.md`, §1.1 (normal form
at a generic inner point, (SN)) and §3.4 (the derivation); the square package
`paket-quadrat/SquareGeneric.lean`.

The parts of `SquareGeneric.lean` that do not involve the column number are imported unchanged:
the function field `GField K d` in the entries of `S` (`(d+1) × (d+1)`) and `T` (`2 × 2`), the
generic matrices `Sg`, `Tg`, the inner point `prow = (T₀₀, T₀₁)`, `vT = T⁻¹ e₁` and the
derivation `Dg = ∂/∂T₀₁`. This file copies the parts that carry the column number, with
`Fin (d + 1)` replaced by `Fin m` on the side of the second factor:

* `genAlgR`: the generic normal form of `alg : BilinearAlgorithm K (d + 1) 2 m r`;
* `genSN1R`, `genSN2R`: (N1) and (N2) there (as `genSN1Sq`, `genSN2Sq`);
* `not_hasChain_genAlgR`: the generic normal form has no chain (`RectFamily.HasChain`), by
  `RectKern.satzR_kern`.

The proofs are those of `SquareGeneric.lean`; the minor in `genInjR` is still an
`n × n` minor (the unknowns are the `n` coefficients of `a`), so nothing changes there.
`beta_eq_zero_of_vT` is not copied: `satzR_kern` needs no hypothesis on terms with
`β_t(v ·ᵀ) = 0`.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace Rect

open Module YangN4Haupt MvPolynomial Matrix Square
open YangN3Teil2 (outer outer_apply basisVec changeBasis changeBasis_alpha_apply
  changeBasis_beta_apply mul_unitMatrix_mul sum_smul_outer outer_basisVec
  linearForm_eq_zero_of_unitMatrix exists_vecMul_ne_zero removeZeroAlpha)
open SatzC444 (IsDeriv form_outer exists_submatrix_det_ne_zero)

universe u

section Generic

variable {K : Type u} [Field K] {d m : ℕ}

/-- **The generic normal form** of `alg`: the change of basis R3 of Lemma 6 with the generic
matrices `S`, `T`, after extending the field to `GField K d`. -/
noncomputable def genAlgR {r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r) :
    BilinearAlgorithm (GField K d) (d + 1) 2 m r :=
  changeBasis (alg.baseChange (GField K d)) (Sg K d) (Tg K d) (isUnit_det_Sg K d)
    (isUnit_det_Tg K d)

variable {r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

theorem baseChangeR_alpha (t : Fin r) :
    (alg.baseChange (GField K d)).alpha t = extendForm (alg.alpha t) := rfl

theorem baseChangeR_alpha_unit (t : Fin r) (i : Fin (d + 1)) (j : Fin 2) :
    (alg.baseChange (GField K d)).alpha t (unitMatrix i j) =
      algebraMap K (GField K d) (alg.alpha t (unitMatrix i j)) := by
  rw [← unitMatrix_map, BilinearAlgorithm.baseChange_alpha_map]

theorem baseChangeR_beta_unit (t : Fin r) (i : Fin 2) (j : Fin m) :
    (alg.baseChange (GField K d)).beta t (unitMatrix i j) =
      algebraMap K (GField K d) (alg.beta t (unitMatrix i j)) := by
  rw [← unitMatrix_map, BilinearAlgorithm.baseChange_beta_map]

/-- `∑_i x_i (a_t)_i` of the generic normal form is `α_t((S x) pᵀ)`. -/
theorem genAlgR_avecs (t : Fin r) (x : Fin (d + 1) → GField K d) :
    ∑ i, x i * avecsR (genAlgR alg) t i =
      (alg.baseChange (GField K d)).alpha t (outer (Sg K d *ᵥ x) (prow K d)) := by
  rw [← sum_smul_outer, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  simp only [avecsR, genAlgR, changeBasis_alpha_apply, mul_unitMatrix_mul]
  rfl

/-- `β_t(emb z)` of the generic normal form is `β_t(v zᵀ)` with `v = T⁻¹ e_1`. -/
theorem genAlgR_beta_emb (t : Fin r) (z : Fin m → GField K d) :
    (genAlgR alg).beta t (emb z) = (alg.baseChange (GField K d)).beta t (outer (vT K d) z) := by
  simp only [genAlgR, changeBasis_beta_apply]
  congr 1
  ext i k
  simp [Matrix.mul_apply, Fin.sum_univ_two, emb_apply_zero, emb_apply_one, vT]

/-! ### (N1) and (N2) at the generic point -/

/-- **(N1) at the generic point.** -/
theorem genSN1R (hα : ∀ t, alg.alpha t ≠ 0) : SN1 (d := d) (genAlgR alg) := by
  intro k
  show (genAlgR alg).alpha k (unitMatrix 0 0) ≠ 0
  rw [genAlgR, changeBasis_alpha_apply, mul_unitMatrix_mul]
  obtain ⟨i0, j0, hij⟩ : ∃ i j, alg.alpha k (unitMatrix i j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hα k (linearForm_eq_zero_of_unitMatrix _ h)
  have e : (alg.baseChange (GField K d)).alpha k
      (outer (fun x => Sg K d x 0) (fun y => Tg K d 0 y)) =
      algebraMap (GPoly K d) (GField K d) (polyForm K d (alg.alpha k)
        (fun i => X (Sum.inl (i, 0))) (fun j => X (Sum.inr (0, j)))) := by
    rw [← evL_xg, evL_polyForm, baseChangeR_alpha]
    congr 2
    all_goals
      funext i
      simp [evL, xg, Sg, Tg, matS, matT]
  rw [e]
  apply algebraMap_ne_zero_of_eval K d (Sum.elim (fun ab => basisVec i0 ab.1)
    (fun ab => basisVec j0 ab.2))
  rw [eval_polyForm]
  simp only [eval_X, Sum.elim_inl, Sum.elim_inr]
  rw [outer_basisVec]
  exact hij

/-- At the generic point `p`, the map `a ↦ (α_t(a pᵀ) β_t(w))_t` is injective for every
`w ≠ 0`. -/
theorem genInjR (w : Matrix (Fin 2) (Fin m) (GField K d)) (hw : w ≠ 0) :
    Function.Injective (lmap (d := d) (alg.baseChange (GField K d)) (prow K d) w) := by
  classical
  set algL := alg.baseChange (GField K d) with halgL
  obtain ⟨p0, hp0⟩ := exists_vecMul_ne_zero hw
  have hinj0 := lmap_injective (d := d) algL hp0
  let N : (Fin 2 → GField K d) → Matrix (Fin r) (Fin (d + 1)) (GField K d) := fun p k a =>
    if algL.beta k w ≠ 0 then algL.alpha k (outer (basisVec a) p) else 0
  have hNa : ∀ p a k, (N p *ᵥ a) k =
      if algL.beta k w ≠ 0 then algL.alpha k (outer a p) else 0 := by
    intro p a k
    simp only [Matrix.mulVec, dotProduct, N]
    split_ifs with h
    · rw [linearForm_outer_eq_sum' (algL.alpha k) a p]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · simp
  have hN : ∀ p a, lmap (d := d) algL p w a = 0 ↔ N p *ᵥ a = 0 := by
    intro p a
    constructor
    · intro h
      funext k
      have hk := congrFun h k
      rw [lmap_apply, Pi.zero_apply] at hk
      rw [hNa, Pi.zero_apply]
      split_ifs with hb
      · exact (mul_eq_zero.mp hk).resolve_right hb
      · rfl
    · intro h
      funext k
      have hk := congrFun h k
      rw [hNa, Pi.zero_apply] at hk
      rw [lmap_apply, Pi.zero_apply]
      by_cases hb : algL.beta k w = 0
      · rw [hb, mul_zero]
      · rw [ite_eq_left hb] at hk
        rw [hk, zero_mul]
  have hinjN0 : ∀ a, N p0 *ᵥ a = 0 → a = 0 := by
    intro a ha
    apply hinj0
    rw [(hN p0 a).mpr ha, map_zero]
  obtain ⟨f, hf⟩ := exists_submatrix_det_ne_zero (N p0) hinjN0
  -- the minor as a polynomial with coefficients in `K`
  let Npoly : Matrix (Fin (d + 1)) (Fin (d + 1)) (GPoly K d) := fun i a =>
    if algL.beta (f i) w ≠ 0 then
      polyForm K d (alg.alpha (f i)) (fun i' => if a = i' then 1 else 0)
        (fun j => X (Sum.inr (0, j)))
    else 0
  have hev : ∀ x : Var d → GField K d, (evL K d x).mapMatrix Npoly =
      (N (fun j => x (Sum.inr (0, j)))).submatrix f id := by
    intro x
    ext i a
    change evL K d x (Npoly i a) = N (fun j => x (Sum.inr (0, j))) (f i) a
    simp only [Npoly, N]
    split_ifs with hb
    · rw [evL_polyForm, halgL, baseChangeR_alpha]
      have hU : (fun i' => evL K d x (if a = i' then 1 else 0)) = basisVec a := by
        funext i'
        simp only [YangN3Teil2.basisVec]
        split_ifs <;> simp
      have hW : (fun j => evL K d x (X (Sum.inr (0, j)))) = fun j => x (Sum.inr (0, j)) := by
        funext j
        simp [evL]
      rw [hU, hW]
    · exact map_zero _
  let x0 : Var d → GField K d := Sum.elim 0 (fun ab => p0 ab.2)
  have hP0 : evL K d x0 Npoly.det ≠ 0 := by
    rw [RingHom.map_det, hev]
    exact hf
  have hPne : Npoly.det ≠ 0 := fun h => hP0 (by rw [h, map_zero])
  have hgen : ((N (prow K d)).submatrix f id).det ≠ 0 := by
    have h := hev (xg K d)
    rw [show (fun j => xg K d (Sum.inr (0, j))) = prow K d from rfl] at h
    rw [← h, ← RingHom.map_det, evL_xg]
    intro h0
    exact hPne (poly_eq_zero_of_algebraMap K d h0)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have hNa0 : N (prow K d) *ᵥ a = 0 := (hN _ a).mp ha
  have hsub : (N (prow K d)).submatrix f id *ᵥ a = 0 := by
    funext i
    have := congrFun hNa0 (f i)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Pi.zero_apply] at this ⊢
    exact this
  exact Matrix.eq_zero_of_mulVec_eq_zero hgen hsub

/-- **(N2) at the generic point.** -/
theorem genSN2R : SN2 (d := d) (genAlgR alg) := by
  intro v hv
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hT := isUnit_det_Tg K d
  have hS := isUnit_det_Sg K d
  have hw : (Tg K d)⁻¹ * v ≠ 0 := by
    intro h0
    apply hv
    rw [← Matrix.one_mul v, ← Matrix.mul_nonsing_inv (Tg K d) hT, Matrix.mul_assoc, h0,
      Matrix.mul_zero]
  have hinj := genInjR alg _ hw
  have hL : lmap (d := d) (alg.baseChange (GField K d)) (prow K d) ((Tg K d)⁻¹ * v)
      (Sg K d *ᵥ g) = 0 := by
    funext k
    have hk := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, fv_apply_apply,
      genAlgR, changeBasis_alpha_apply, changeBasis_beta_apply, mul_unitMatrix_mul] at hk
    rw [Pi.zero_apply, ← hk, lmap_apply, ← sum_smul_outer, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_assoc]
    rfl
  have hSg : Sg K d *ᵥ g = 0 := hinj (hL.trans (map_zero _).symm)
  have hg0 : g = 0 := by
    have := congrArg (fun y => (Sg K d)⁻¹ *ᵥ y) hSg
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS] using this
  intro i
  simp [hg0]

end Generic

/-! ## The chain is impossible at the generic point -/

section Main

variable {K : Type u} [Field K] {d m : ℕ}

/-- **No chain at the generic point** (prose §3.4): over every field `K`, the generic normal
form of a decomposition of `⟨n,2,m⟩` has no chain. -/
theorem not_hasChain_genAlgR {r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r) :
    ¬ HasChain (genAlgR alg) := by
  classical
  rintro ⟨e, μ, ξ, he, hξ, hSe, hq⟩
  set w0 : Var d := Sum.inr (0, 1) with hw0
  have hD := isDeriv_Dg K d w0
  set algL := alg.baseChange (GField K d) with halgL
  have hS := isUnit_det_Sg K d
  let E : (Fin (d + 1) → GField K d) →ₗ[GField K d] (Fin m → GField K d) :=
    e ∘ₗ Matrix.mulVecLin (Sg K d)⁻¹
  have hSinj : Function.Injective (Matrix.mulVecLin (Sg K d)) := by
    intro x y hxy
    have h2 := congrArg (fun z => (Sg K d)⁻¹ *ᵥ z) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS] using h2
  have hav : ∀ t x, aform (genAlgR alg) t x = algL.alpha t (outer (Sg K d *ᵥ x) (prow K d)) :=
    fun t x => genAlgR_avecs alg t x
  refine satzR_kern algL hD ?_ ?_ (prow K d) (vT K d) (prow_dot_vT K d) ?_ E ?_ μ ?_
    (fun i => Sg K d *ᵥ ξ i) ?_ ?_
  · intro t i j
    rw [baseChangeR_alpha_unit, Dg_algebraMap]
  · intro t i j
    rw [baseChangeR_beta_unit, Dg_algebraMap]
  · -- `(Dp)·v = v_1 = (T⁻¹)₁₁ = T₀₀ / det T ≠ 0`
    have hDp : (fun j => Dg K d w0 (prow K d j)) = fun j => if j = 1 then 1 else 0 := by
      funext j
      rw [prow, Dg_xg, hw0]
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and]
    rw [hDp]
    show (∑ j, (if j = 1 then (1 : GField K d) else 0) * vT K d j) ≠ 0
    rw [Fin.sum_univ_two, ite_eq_right (by decide), ite_eq_left rfl, zero_mul, one_mul, zero_add,
      vT_one]
    exact mul_ne_zero (inv_ne_zero (det_Tg_ne_zero K d)) (xg_ne_zero K d _)
  · intro x y hxy
    have h1 : (Sg K d)⁻¹ *ᵥ x = (Sg K d)⁻¹ *ᵥ y := he hxy
    have h2 := congrArg (fun z => Sg K d *ᵥ z) h1
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS] using h2
  · intro t x
    have h := hSe t ((Sg K d)⁻¹ *ᵥ x)
    rw [genAlgR_beta_emb, hav, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS,
      Matrix.one_mulVec] at h
    exact h
  · exact hξ.map' (Matrix.mulVecLin (Sg K d)) (LinearMap.ker_eq_bot.mpr hSinj)
  · intro t
    have h := hq t
    rw [hav, hav, hav] at h
    exact h

end Main

end Rect
end YangBounds

/-! ## Axiom check (output appears in the build log)

Expected for each: `[propext, Classical.choice, Quot.sound]`. -/

#print axioms YangBounds.Rect.genSN1R
#print axioms YangBounds.Rect.genSN2R
#print axioms YangBounds.Rect.not_hasChain_genAlgR
