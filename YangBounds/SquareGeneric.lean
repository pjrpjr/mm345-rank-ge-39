module

public import YangBounds.SquareSymm
public import YangBounds.SquareKern
public import YangBounds.SatzC444Generisch

@[expose] public section

/-!
# Square formats `⟨n,2,n⟩`: the generic point for every `n`

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the generic point for `⟨n,2,n⟩`; its base change and normal form are reused by
`RectGeneric.lean` and `PlusOneGeneric.lean`. Needed for the end theorems `yang_plus_one_all`,
`plus_one_bundle`, `rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-quadrat/SquareGeneric.lean` (stage 3 there). Declarations that no
end theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below
refer to that origin.

Sources: the proof proposal `erkundung/n2n/chatgpt-allgemeiner-gemeinsamer-kern.md`, §1.1
(generic normal form) and §2 (derivation of (S)); the building plan
`erkundung/n2n/claude/lean-bauplan.md`, §3.4.

This file generalises `SatzC444Generisch.lean` (`⟨4,2,4⟩`, variables `Var 3`) to `⟨n,2,n⟩`,
`n = d + 1`, variables `Var d`, with the same proofs. Only `m = n` is built.

## The generic normal form

For a decomposition `alg` of `⟨n,2,n⟩` over a field `K` let `GField K d` be the field of
rational functions over `K` in the `(d+1)² + 4` entries of an `n × n` matrix `S` and a `2 × 2`
matrix `T` (the variables `Var d` of `YangN4Haupt`, the same as in the proof of Lemma 6), and
`Sg K d`, `Tg K d` these generic matrices (both invertible). The **generic normal form** is

  `genAlgSq alg := changeBasis (alg.baseChange (GField K d)) (Sg K d) (Tg K d) _ _`,

the change of basis R3 at the generic point. Its inner point is `p = (T₀₀, T₀₁)` (`prow`, row
`0` of `T`), with `v = T⁻¹ e_1` (`vT`), `p·v = 0`. The derivation is `∂/∂T₀₁` (`Dg K d w0` with
`w0 = T₀₁`), built from a ring homomorphism into the dual numbers; it kills `K`, so the
coefficients of `alg.baseChange` are constant, and `(Dp)·v = T₀₀ / det T ≠ 0`.

## Main results

* `genSN1Sq`: if no `α_t` is the zero form, `genAlgSq alg` satisfies (N1).
* `genSN2Sq`: `genAlgSq alg` satisfies (N2) (minor argument: for every support of `β(w)` an
  invertible `n × n` minor at some point gives a nonzero polynomial over `K`).
* `isDeriv_Dg`, `Dg_algebraMap`, `Dg_xg`: the derivation.
* `beta_eq_zero_of_vT`: a term with `β_t(v ·ᵀ) = 0` at the generic `v` has `β_t = 0`
  (gives hypothesis `hb` of `satzC_kern_sq`).
* `not_isSymmSq_genAlgSq`: for `2r < n(3n+1)` the generic normal form is not symmetric
  (`IsSymmSq` of `SquareSymm.lean`), via `satzC_kern_sq`.

## Deviation from the proposal (agreed)

The proposal works over `K(z)` with one variable, the fixed normal form
`T = [[1, −z], [0, 1]]`, `p = (1, z)`, `v = (−z, 1)ᵀ` and `D = d/dz`. Here all entries of `S`
and `T` are variables and `D = ∂/∂T₀₁`; the roles are the same.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace Square

open Module YangN4Haupt MvPolynomial Matrix
open YangN3Teil2 (outer outer_apply basisVec changeBasis changeBasis_alpha_apply
  changeBasis_beta_apply mul_unitMatrix_mul sum_smul_outer outer_basisVec
  linearForm_eq_zero_of_unitMatrix exists_vecMul_ne_zero removeZeroAlpha)
open SatzC444 (IsDeriv form_outer exists_submatrix_det_ne_zero)

universe u

section Generic

variable (K : Type u) [Field K] (d : ℕ)

/-- Polynomials over `K` in the entries of `S` and `T`. -/
abbrev GPoly := MvPolynomial (Var d) K

/-- The field of rational functions in the entries of `S` and `T`. -/
abbrev GField := FractionRing (GPoly K d)

/-- The generic point: every variable as an element of `GField K d`. -/
noncomputable def xg : Var d → GField K d := fun w => algebraMap (GPoly K d) (GField K d) (X w)

/-- Evaluation of polynomials over `K` at a point of `GField K d`. -/
noncomputable def evL (x : Var d → GField K d) : GPoly K d →+* GField K d :=
  eval₂Hom (algebraMap K (GField K d)) x

theorem algebraMap_C (c : K) :
    algebraMap (GPoly K d) (GField K d) (C c) = algebraMap K (GField K d) c := by
  rw [IsScalarTower.algebraMap_apply K (GPoly K d) (GField K d), MvPolynomial.algebraMap_eq]

theorem evL_xg : evL K d (xg K d) = algebraMap (GPoly K d) (GField K d) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [evL, coe_eval₂Hom, eval₂_C, algebraMap_C]
  · intro w
    simp only [evL, coe_eval₂Hom, eval₂_X, xg]

theorem poly_eq_zero_of_algebraMap {P : GPoly K d}
    (h : algebraMap (GPoly K d) (GField K d) P = 0) : P = 0 :=
  IsFractionRing.injective (GPoly K d) (GField K d) (by rw [h, map_zero])

theorem algebraMap_ne_zero_of_eval {P : GPoly K d} (pt : Var d → K) (h : eval pt P ≠ 0) :
    algebraMap (GPoly K d) (GField K d) P ≠ 0 := by
  intro h0
  apply h
  rw [poly_eq_zero_of_algebraMap K d h0, map_zero]

theorem xg_ne_zero (w : Var d) : xg K d w ≠ 0 :=
  algebraMap_ne_zero_of_eval K d (fun _ => 1) (by simp)

/-- `∑_{i,j} φ(e_{ij}) U_i W_j` as a polynomial. -/
noncomputable def polyForm {a b : ℕ} (φ : Matrix (Fin a) (Fin b) K →ₗ[K] K)
    (U : Fin a → GPoly K d) (W : Fin b → GPoly K d) : GPoly K d :=
  ∑ i, ∑ j, C (φ (unitMatrix i j)) * (U i * W j)

theorem evL_polyForm (x : Var d → GField K d) {a b : ℕ} (φ : Matrix (Fin a) (Fin b) K →ₗ[K] K)
    (U : Fin a → GPoly K d) (W : Fin b → GPoly K d) :
    evL K d x (polyForm K d φ U W) =
      extendForm (L := GField K d) φ
        (outer (fun i => evL K d x (U i)) (fun j => evL K d x (W j))) := by
  rw [extendForm_apply]
  simp only [polyForm, map_sum, map_mul, outer_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [evL]

theorem eval_polyForm (pt : Var d → K) {a b : ℕ} (φ : Matrix (Fin a) (Fin b) K →ₗ[K] K)
    (U : Fin a → GPoly K d) (W : Fin b → GPoly K d) :
    eval pt (polyForm K d φ U W) = φ (outer (fun i => eval pt (U i)) (fun j => eval pt (W j))) := by
  rw [form_outer]
  simp only [polyForm, map_sum, map_mul, eval_C]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### The generic matrices -/

/-- The generic `(d+1) × (d+1)` matrix `S`. -/
noncomputable def Sg : Matrix (Fin (d + 1)) (Fin (d + 1)) (GField K d) := matS (d := d) (xg K d)

/-- The generic `2 × 2` matrix `T`. -/
noncomputable def Tg : Matrix (Fin 2) (Fin 2) (GField K d) := matT (d := d) (xg K d)

theorem det_Sg_ne_zero : (Sg K d).det ≠ 0 := by
  classical
  have h : Sg K d = (algebraMap (GPoly K d) (GField K d)).mapMatrix
      (matS (d := d) (fun w => (X w : GPoly K d))) := by
    ext i j; rfl
  rw [h, ← RingHom.map_det]
  apply algebraMap_ne_zero_of_eval K d
    (Sum.elim (fun ab => (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) ab.1 ab.2) 0)
  rw [RingHom.map_det]
  have h1 : (eval (Sum.elim (fun ab => (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) ab.1 ab.2)
      0)).mapMatrix (matS (d := d) (fun w => (X w : GPoly K d))) = 1 := by
    ext i j
    simp [matS]
  rw [h1, Matrix.det_one]
  exact one_ne_zero

theorem det_Tg_ne_zero : (Tg K d).det ≠ 0 := by
  classical
  have h : Tg K d = (algebraMap (GPoly K d) (GField K d)).mapMatrix
      (matT (d := d) (fun w => (X w : GPoly K d))) := by
    ext i j; rfl
  rw [h, ← RingHom.map_det]
  apply algebraMap_ne_zero_of_eval K d
    (Sum.elim 0 (fun ab => (1 : Matrix (Fin 2) (Fin 2) K) ab.1 ab.2))
  rw [RingHom.map_det]
  have h1 : (eval (Sum.elim 0
      (fun ab => (1 : Matrix (Fin 2) (Fin 2) K) ab.1 ab.2))).mapMatrix
        (matT (d := d) (fun w => (X w : GPoly K d))) = 1 := by
    ext i j
    simp [matT]
  rw [h1, Matrix.det_one]
  exact one_ne_zero

theorem isUnit_det_Sg : IsUnit (Sg K d).det := isUnit_iff_ne_zero.mpr (det_Sg_ne_zero K d)

theorem isUnit_det_Tg : IsUnit (Tg K d).det := isUnit_iff_ne_zero.mpr (det_Tg_ne_zero K d)

/-- The generic point `p = (T₀₀, T₀₁)` (row `0` of `T`). -/
noncomputable def prow : Fin 2 → GField K d := fun j => xg K d (Sum.inr (0, j))

/-- The point `v = T⁻¹ e_1` (it satisfies `p·v = 0`). -/
noncomputable def vT : Fin 2 → GField K d := fun i => (Tg K d)⁻¹ i 1

theorem Tg_inv_apply (i j : Fin 2) :
    (Tg K d)⁻¹ i j = ((Tg K d).det)⁻¹ * (Matrix.adjugate (Tg K d)) i j := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

theorem vT_zero : vT K d 0 = ((Tg K d).det)⁻¹ * -(xg K d (Sum.inr (0, 1))) := by
  rw [vT, Tg_inv_apply, Matrix.adjugate_fin_two]
  simp [Tg, matT]

theorem vT_one : vT K d 1 = ((Tg K d).det)⁻¹ * xg K d (Sum.inr (0, 0)) := by
  rw [vT, Tg_inv_apply, Matrix.adjugate_fin_two]
  simp [Tg, matT]

theorem prow_dot_vT : prow K d ⬝ᵥ vT K d = 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv (Tg K d) (isUnit_det_Tg K d)) 0) 1
  rw [Matrix.mul_apply, Matrix.one_apply_ne (by decide)] at h
  exact h

/-! ### The generic normal form -/

variable {K d}

/-- **The generic normal form** of `alg`: the change of basis R3 of Lemma 6 with the generic
matrices `S`, `T`, after extending the field to `GField K d`. -/
noncomputable def genAlgSq {r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 (d + 1) r) :
    BilinearAlgorithm (GField K d) (d + 1) 2 (d + 1) r :=
  changeBasis (alg.baseChange (GField K d)) (Sg K d) (Tg K d) (isUnit_det_Sg K d)
    (isUnit_det_Tg K d)

variable {r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 (d + 1) r)

theorem baseChange_alpha (t : Fin r) :
    (alg.baseChange (GField K d)).alpha t = extendForm (alg.alpha t) := rfl

theorem baseChange_beta (t : Fin r) :
    (alg.baseChange (GField K d)).beta t = extendForm (alg.beta t) := rfl

theorem unitMatrix_map {a b : ℕ} (i : Fin a) (j : Fin b) :
    (unitMatrix i j : Matrix (Fin a) (Fin b) K).map (algebraMap K (GField K d)) =
      unitMatrix i j := by
  ext x y
  simp only [Matrix.map_apply, unitMatrix, Matrix.of_apply]
  split_ifs <;> simp

theorem baseChange_alpha_unit (t : Fin r) (i : Fin (d + 1)) (j : Fin 2) :
    (alg.baseChange (GField K d)).alpha t (unitMatrix i j) =
      algebraMap K (GField K d) (alg.alpha t (unitMatrix i j)) := by
  rw [← unitMatrix_map, BilinearAlgorithm.baseChange_alpha_map]

theorem baseChange_beta_unit (t : Fin r) (i : Fin 2) (j : Fin (d + 1)) :
    (alg.baseChange (GField K d)).beta t (unitMatrix i j) =
      algebraMap K (GField K d) (alg.beta t (unitMatrix i j)) := by
  rw [← unitMatrix_map, BilinearAlgorithm.baseChange_beta_map]

/-- `∑_i x_i (a_t)_i` of the generic normal form is `α_t((S x) pᵀ)`. -/
theorem genAlgSq_avecs (t : Fin r) (x : Fin (d + 1) → GField K d) :
    ∑ i, x i * avecsSq (genAlgSq alg) t i =
      (alg.baseChange (GField K d)).alpha t (outer (Sg K d *ᵥ x) (prow K d)) := by
  rw [← sum_smul_outer, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  simp only [avecsSq, genAlgSq, changeBasis_alpha_apply, mul_unitMatrix_mul]
  rfl

/-- `β_t(emb z)` of the generic normal form is `β_t(v zᵀ)` with `v = T⁻¹ e_1`. -/
theorem genAlgSq_beta_emb (t : Fin r) (z : Fin (d + 1) → GField K d) :
    (genAlgSq alg).beta t (emb z) = (alg.baseChange (GField K d)).beta t (outer (vT K d) z) := by
  simp only [genAlgSq, changeBasis_beta_apply]
  congr 1
  ext i k
  simp [Matrix.mul_apply, Fin.sum_univ_two, emb_apply_zero, emb_apply_one, vT]

/-! ### (N1) and (N2) at the generic point -/

/-- **(N1) at the generic point.** -/
theorem genSN1Sq (hα : ∀ t, alg.alpha t ≠ 0) : SN1 (d := d) (genAlgSq alg) := by
  intro k
  show (genAlgSq alg).alpha k (unitMatrix 0 0) ≠ 0
  rw [genAlgSq, changeBasis_alpha_apply, mul_unitMatrix_mul]
  obtain ⟨i0, j0, hij⟩ : ∃ i j, alg.alpha k (unitMatrix i j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hα k (linearForm_eq_zero_of_unitMatrix _ h)
  have e : (alg.baseChange (GField K d)).alpha k
      (outer (fun x => Sg K d x 0) (fun y => Tg K d 0 y)) =
      algebraMap (GPoly K d) (GField K d) (polyForm K d (alg.alpha k)
        (fun i => X (Sum.inl (i, 0))) (fun j => X (Sum.inr (0, j)))) := by
    rw [← evL_xg, evL_polyForm, baseChange_alpha]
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
theorem genInj (w : Matrix (Fin 2) (Fin (d + 1)) (GField K d)) (hw : w ≠ 0) :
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
    · rw [evL_polyForm, halgL, baseChange_alpha]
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
theorem genSN2Sq : SN2 (d := d) (genAlgSq alg) := by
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
  have hinj := genInj alg _ hw
  have hL : lmap (d := d) (alg.baseChange (GField K d)) (prow K d) ((Tg K d)⁻¹ * v)
      (Sg K d *ᵥ g) = 0 := by
    funext k
    have hk := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, fv_apply_apply,
      genAlgSq, changeBasis_alpha_apply, changeBasis_beta_apply, mul_unitMatrix_mul] at hk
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

/-! ## The derivation `∂/∂T₀₁` on `GField K d` -/

section Derivation

variable (K : Type u) [Field K] (d : ℕ) (w0 : Var d)

/-- `f ↦ f + ε ∂f/∂X_{w0}` on polynomials, with values in the dual numbers over `GField K d`. -/
noncomputable def φ0 : GPoly K d →+* DualNumber (GField K d) :=
  eval₂Hom ((TrivSqZeroExt.inlHom (GField K d) (GField K d)).comp (algebraMap K (GField K d)))
    (fun w => TrivSqZeroExt.inl (xg K d w) + if w = w0 then TrivSqZeroExt.inr 1 else 0)

theorem fst_φ0 (f : GPoly K d) : (φ0 K d w0 f).fst = algebraMap (GPoly K d) (GField K d) f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp [φ0, algebraMap_C]
  | add p q hp hq =>
    rw [RingHom.map_add, TrivSqZeroExt.fst_add, hp, hq, RingHom.map_add]
  | mul_X p w hp =>
    rw [RingHom.map_mul, TrivSqZeroExt.fst_mul, hp, RingHom.map_mul]
    congr 1
    simp only [φ0, coe_eval₂Hom, eval₂_X, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, xg]
    split_ifs <;> simp

theorem φ0_units (y : nonZeroDivisors (GPoly K d)) : IsUnit (φ0 K d w0 y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_φ0, isUnit_iff_ne_zero]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2

/-- `φ0` extended to the fraction field. -/
noncomputable def ψ : GField K d →+* DualNumber (GField K d) :=
  IsLocalization.lift (M := nonZeroDivisors (GPoly K d)) (φ0_units K d w0)

theorem ψ_algebraMap (f : GPoly K d) :
    ψ K d w0 (algebraMap (GPoly K d) (GField K d) f) = φ0 K d w0 f :=
  IsLocalization.lift_eq _ f

theorem fst_ψ (z : GField K d) : (ψ K d w0 z).fst = z := by
  have h : ((TrivSqZeroExt.fstHom (GField K d) (GField K d) (GField K d)).toRingHom.comp
      (ψ K d w0)) =
      RingHom.id (GField K d) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (GPoly K d))
    refine RingHom.ext fun f => ?_
    show (ψ K d w0 (algebraMap (GPoly K d) (GField K d) f)).fst =
      algebraMap (GPoly K d) (GField K d) f
    rw [ψ_algebraMap, fst_φ0]
  exact congrArg (fun F : GField K d →+* GField K d => F z) h

/-- The derivation `∂/∂X_{w0}` on `GField K d`. -/
noncomputable def Dg (z : GField K d) : GField K d := (ψ K d w0 z).snd

theorem isDeriv_Dg : IsDeriv (Dg K d w0) where
  add a b := by simp only [Dg, RingHom.map_add, TrivSqZeroExt.snd_add]
  mul a b := by
    simp only [Dg, RingHom.map_mul, TrivSqZeroExt.snd_mul, fst_ψ, smul_eq_mul, op_smul_eq_mul]

theorem Dg_algebraMap (c : K) : Dg K d w0 (algebraMap K (GField K d) c) = 0 := by
  rw [← algebraMap_C, Dg, ψ_algebraMap]
  simp [φ0]

theorem Dg_xg (w : Var d) : Dg K d w0 (xg K d w) = if w = w0 then 1 else 0 := by
  rw [xg, Dg, ψ_algebraMap]
  simp only [φ0, coe_eval₂Hom, eval₂_X, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add]
  split_ifs <;> simp

end Derivation

/-! ## Satz C and Folgerung C1 at the generic point -/

section Main

variable {K : Type u} [Field K] {d : ℕ}

/-- If `β_t(v zᵀ) = 0` for all `z` at `v = T⁻¹ e_1`, then `β_t = 0`. -/
theorem beta_eq_zero_of_vT {r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 (d + 1) r) (t : Fin r)
    (h : ∀ z, (alg.baseChange (GField K d)).beta t (outer (vT K d) z) = 0) : alg.beta t = 0 := by
  apply linearForm_eq_zero_of_unitMatrix
  have hk : ∀ k : Fin (d + 1),
      alg.beta t (unitMatrix 0 k) = 0 ∧ alg.beta t (unitMatrix 1 k) = 0 := by
    intro k
    have hm : outer (vT K d) (basisVec k) =
        vT K d 0 • (unitMatrix 0 k : Matrix (Fin 2) (Fin (d + 1)) (GField K d)) +
          vT K d 1 • (unitMatrix 1 k : Matrix (Fin 2) (Fin (d + 1)) (GField K d)) := by
      ext i l
      by_cases hkl : k = l
      · subst hkl
        fin_cases i <;> simp [outer_apply, unitMatrix, basisVec]
      · fin_cases i <;> simp [outer_apply, unitMatrix, basisVec, hkl, Ne.symm hkl]
    have hz := h (basisVec k)
    rw [hm, map_add, map_smul, map_smul, baseChange_beta_unit, baseChange_beta_unit,
      smul_eq_mul, smul_eq_mul] at hz
    set c0 := alg.beta t (unitMatrix 0 k)
    set c1 := alg.beta t (unitMatrix 1 k)
    have hv0 := vT_zero K d
    have hv1 := vT_one K d
    rw [hv0, hv1] at hz
    have hdet := det_Tg_ne_zero K d
    have hlin : -(xg K d (Sum.inr (0, 1))) * algebraMap K (GField K d) c0 +
        xg K d (Sum.inr (0, 0)) * algebraMap K (GField K d) c1 = 0 := by
      have hz' : ((Tg K d).det)⁻¹ * (-(xg K d (Sum.inr (0, 1))) * algebraMap K (GField K d) c0 +
          xg K d (Sum.inr (0, 0)) * algebraMap K (GField K d) c1) = 0 := by
        linear_combination hz
      rcases mul_eq_zero.mp hz' with h0 | h0
      · exact absurd h0 (inv_ne_zero hdet)
      · exact h0
    have hpoly : -(X (Sum.inr (0, 1)) : GPoly K d) * C c0 + X (Sum.inr (0, 0)) * C c1 = 0 := by
      apply poly_eq_zero_of_algebraMap K d
      rw [map_add, map_mul, map_mul, map_neg, algebraMap_C, algebraMap_C]
      exact hlin
    have e1 := congrArg (eval (Sum.elim 0 (fun ab => if ab.2 = 0 then (1 : K) else 0))) hpoly
    have e0 := congrArg (eval (Sum.elim 0 (fun ab => if ab.2 = 1 then (1 : K) else 0))) hpoly
    simp at e0 e1
    exact ⟨e0, e1⟩
  intro i k
  fin_cases i
  · exact (hk k).1
  · exact (hk k).2

/-- **Satz C at the generic point for `⟨n,2,n⟩`**, `n = d + 1` (proposal §2.2–§2.4): over every
field `K`, the generic normal form of a decomposition of `⟨n,2,n⟩` of length `r` with
`2r < n(3n+1)` is not symmetric. -/
theorem not_isSymmSq_genAlgSq {r : ℕ} (hr : 2 * r < (d + 1) * (3 * (d + 1) + 1))
    (alg : BilinearAlgorithm K (d + 1) 2 (d + 1) r) :
    ¬ IsSymmSq (genAlgSq alg) := by
  classical
  rintro ⟨e, μ, he⟩
  set w0 : Var d := Sum.inr (0, 1) with hw0
  have hD := isDeriv_Dg K d w0
  set algL := alg.baseChange (GField K d) with halgL
  have hS := isUnit_det_Sg K d
  let E : (Fin (d + 1) → GField K d) →ₗ[GField K d] (Fin (d + 1) → GField K d) :=
    e.toLinearMap ∘ₗ Matrix.mulVecLin (Sg K d)⁻¹
  refine satzC_kern_sq algL hD hr ?_ ?_ (prow K d) (vT K d) (prow_dot_vT K d) ?_ ?_ E ?_ μ ?_
  · intro t i j
    rw [baseChange_alpha_unit, Dg_algebraMap]
  · intro t i j
    rw [baseChange_beta_unit, Dg_algebraMap]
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
  · intro t hv z
    have h0 := beta_eq_zero_of_vT alg t hv
    rw [halgL, baseChange_beta, h0]
    simp [extendForm]
  · intro x y hxy
    have h1 : (Sg K d)⁻¹ *ᵥ x = (Sg K d)⁻¹ *ᵥ y := e.injective hxy
    have h2 := congrArg (fun z => Sg K d *ᵥ z) h1
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS] using h2
  · intro t x
    have h := he t ((Sg K d)⁻¹ *ᵥ x)
    rw [genAlgSq_beta_emb, genAlgSq_avecs, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS,
      Matrix.one_mulVec] at h
    exact h

end Main


end Square
end YangBounds

/-! ## Axiom check (output appears in the build log)

Expected for each: `[propext, Classical.choice, Quot.sound]`. -/

#print axioms YangBounds.Square.genSN1Sq
#print axioms YangBounds.Square.genSN2Sq
#print axioms YangBounds.Square.isDeriv_Dg
#print axioms YangBounds.Square.not_isSymmSq_genAlgSq
