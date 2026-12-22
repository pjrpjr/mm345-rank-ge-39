module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.E425End

@[expose] public section

/-!
# `⟨4,2,5⟩`: change of basis in `X` with a movable base point `x₀`

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: change of basis in `X` with a movable base point, for `⟨4,2,5⟩`. Needed for
the end theorems `yang_plus_one_all`, `plus_one_bundle`, `rank_four_two_five_eq_32`
(`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425/T425Rebase.lean` (stage E3 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Sources: `erkundung/chatgpt-425-geschlossene-beweisfassung.md` §2 (normal form, (SN), the
choice of `x₀`), §7.3 C2 (new choice of the base point); the Bestandsaufnahme
`erkundung/n2n/opus-bestandsaufnahme-lean-425.md` §1.1 („Umnormierung an einem beliebigen
zulässigen Basispunkt (Basiswechsel in X …, e₀ ↦ x₀′; SN1, SN2, Länge und `QuadPolar`
bleiben)“) and §3, Einschränkung 2.

## Setting

The packages `paket-rechteck`, `paket-n4` and `paket-425` work with a normal form
`alg : BilinearAlgorithm K (d+1) 2 m r` whose base point is `x₀ = e₀`: `a_t(u) = aform alg t u`,
`b_t(y) = β_t(emb y)`, `J = Ψ(e₀, Y)`. For an invertible `S ∈ GL(d+1)` the decomposition

  `α'_t(A) = α_t(S A)`, `β'_t = β_t`, `C'_t = S⁻¹ C_t`   (`rebase alg S hS`)

is again a decomposition of the same format and length. Its linear forms on `X` are
`a'_t = a_t ∘ S` (`aform_rebase`), its `b` is the same (`bmap_rebase`), and its base point is
`e₀` in the new coordinates, i.e. `x₀' = S e₀` in the old ones. So `rebase alg S hS` is the
normal form „at the base point `S e₀`“, with the completion `S e₁, …, S e_d`.

## Main results

* `rebase`, `aform_rebase`, `bmap_rebase`, `fv_rebase`: the new decomposition and its forms.
* `sn1_iff`, `sn1_rebase_iff`: (SN1) of the new form says exactly that `a(S e₀)` has no zero
  coordinate (the base point is admissible).
* `sn2_rebase`, `quadPolar_rebase`: (SN2) and (QuadPolar) carry over to every change of basis.
* `exists_matrix_col0`, `exists_matrix_col01`: every `x₀ ≠ 0` is the first column, every
  independent pair `(x₀, x₁)` the first two columns of an invertible matrix.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace T425

open Module YangN4Haupt Rect Square N4 Matrix

universe u

/-! ## The new decomposition -/

section Rebase

variable {K : Type u} [Field K] {d m r : ℕ}

/-- Left multiplication by `S` on `(d+1) × 2` matrices, as a linear map. -/
def lmulS (S : Matrix (Fin (d + 1)) (Fin (d + 1)) K) :
    Matrix (Fin (d + 1)) (Fin 2) K →ₗ[K] Matrix (Fin (d + 1)) (Fin 2) K where
  toFun A := S * A
  map_add' A B := Matrix.mul_add S A B
  map_smul' c A := Matrix.mul_smul S c A

/-- **The decomposition at the base point `S e₀`**: `α'_t(A) = α_t(S A)`, `β' = β`,
`C'_t = S⁻¹ C_t`. -/
noncomputable def rebase (alg : BilinearAlgorithm K (d + 1) 2 m r) (S : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hS : IsUnit S.det) : BilinearAlgorithm K (d + 1) 2 m r where
  alpha t := (alg.alpha t).comp (lmulS S)
  beta := alg.beta
  coeff t := S⁻¹ * alg.coeff t
  correct A B := by
    have h := alg.correct (S * A) B
    have e : A * B = S⁻¹ * (S * A * B) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹, Matrix.nonsing_inv_mul S hS, Matrix.one_mul]
    rw [e, h, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul]
    rfl

variable (alg : BilinearAlgorithm K (d + 1) 2 m r) {S : Matrix (Fin (d + 1)) (Fin (d + 1)) K}
  (hS : IsUnit S.det)

theorem rebase_alpha (t : Fin r) (A : Matrix (Fin (d + 1)) (Fin 2) K) :
    (rebase alg S hS).alpha t A = alg.alpha t (S * A) := rfl

theorem rebase_beta : (rebase alg S hS).beta = alg.beta := rfl

/-- `α_t(e_{i,0}) = a_t(e_i)`. -/
theorem avecsR_eq_aform (t : Fin r) (i : Fin (d + 1)) :
    avecsR alg t i = aform alg t (Pi.single i 1) := by
  classical
  rw [aform_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- `S e_{i,0} = ∑_k S_{k i} e_{k,0}`. -/
theorem mul_eA (S : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (i : Fin (d + 1)) :
    S * (eA i 0 : Matrix (Fin (d + 1)) (Fin 2) K) = ∑ k, S k i • (eA k 0 : Matrix _ _ K) := by
  ext a b
  simp only [eA, unitMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hb : b = 0
  · simp [hb]
  · simp [hb]

/-- The coefficients of the new form: `α'_t(e_{i,0}) = ∑_k S_{k i} α_t(e_{k,0})`. -/
theorem avecsR_rebase (t : Fin r) (i : Fin (d + 1)) :
    avecsR (rebase alg S hS) t i = ∑ k, S k i * avecsR alg t k := by
  simp only [avecsR, rebase_alpha, mul_eA, map_sum, map_smul, smul_eq_mul]

/-- **The new linear forms on `X`**: `a'_t = a_t ∘ S`. -/
theorem aform_rebase (t : Fin r) (u : Fin (d + 1) → K) :
    aform (rebase alg S hS) t u = aform alg t (S *ᵥ u) := by
  simp only [aform_apply, avecsR_rebase, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `b` does not change. -/
theorem bmap_rebase : bmap (rebase alg S hS) = bmap alg := rfl

/-- `f'_i(v) = ∑_k S_{k i} f_k(v)`. -/
theorem fv_rebase (i : Fin (d + 1)) (v : Matrix (Fin 2) (Fin m) K) :
    fv (rebase alg S hS) i v = ∑ k, S k i • fv alg k v := by
  funext t
  simp only [fv, prodMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  have h := avecsR_rebase alg hS t i
  simp only [avecsR] at h
  rw [h, rebase_beta, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- (SN1) says that `a(e₀)` has no zero coordinate. -/
theorem sn1_iff : SN1 alg ↔ ∀ t, aform alg t (Pi.single 0 1) ≠ 0 := by
  simp only [SN1, ← avecsR_eq_aform]
  rfl

/-- **(SN1) at the new base point**: the new form satisfies (SN1) iff `a(S e₀)` has no zero
coordinate. -/
theorem sn1_rebase_iff :
    SN1 (rebase alg S hS) ↔ ∀ t, aform alg t (S *ᵥ Pi.single 0 1) ≠ 0 := by
  rw [sn1_iff]
  simp only [aform_rebase]

/-- **(SN2) carries over** to every change of basis. -/
theorem sn2_rebase (h2 : SN2 alg) : SN2 (rebase alg S hS) := by
  intro v hv
  have hli := h2 v hv
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg i
  have hsum : ∑ k, (S *ᵥ g) k • fv alg k v = 0 := by
    rw [← hg]
    simp only [fv_rebase, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  have h0 : S *ᵥ g = 0 := funext fun k => hli _ hsum k
  have hinj : Function.Injective (S *ᵥ ·) :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det S).mpr hS)
  have : g = 0 := hinj (by simp only [h0, Matrix.mulVec_zero])
  rw [this]
  rfl

/-- **(QuadPolar) carries over** to every change of basis: `E' = E ∘ S`, `ξ ↦ S ξ` and
`f ↦ f ∘ S⁻¹` translate the statement for the new form into the one for the old form. -/
theorem quadPolar_rebase (hQ : QuadPolar alg) : QuadPolar (rebase alg S hS) := by
  intro E μ hE hSE ι _ ξ ξ' hq f
  have hSSi : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hSiS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have hU : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr hS
  have hUi : IsUnit S⁻¹ := (Matrix.isUnit_iff_isUnit_det S⁻¹).mpr (Matrix.isUnit_nonsing_inv_det S hS)
  let E₀ : (Fin (d + 1) → K) →ₗ[K] (Fin m → K) := E ∘ₗ Matrix.mulVecLin S⁻¹
  have hE₀ : Function.Injective E₀ :=
    hE.comp (Matrix.mulVec_injective_iff_isUnit.mpr hUi)
  have hS₀ : ∀ t x, alg.beta t (emb (E₀ x)) = μ t * aform alg t x := by
    intro t x
    have h := hSE t (S⁻¹ *ᵥ x)
    rw [aform_rebase, Matrix.mulVec_mulVec, hSSi, Matrix.one_mulVec] at h
    exact h
  have hq' : ∀ t, μ t * ∑ j, aform alg t (S *ᵥ ξ j) * aform alg t (S *ᵥ ξ' j) = 0 := by
    intro t
    have h := hq t
    simp only [aform_rebase] at h
    exact h
  have hP := hQ E₀ μ hE₀ hS₀ ι (fun j => S *ᵥ ξ j) (fun j => S *ᵥ ξ' j) hq'
    (f ∘ₗ Matrix.mulVecLin S⁻¹)
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hSiS,
    Matrix.one_mulVec] at hP
  apply Matrix.mulVec_injective_iff_isUnit.mpr hU
  simp only [Matrix.mulVec_zero]
  rw [← hP, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

end Rebase

/-! ## Matrices with prescribed first columns -/

section Columns

variable {K : Type u} [Field K] {e : ℕ}

/-- **Every `x₀ ≠ 0` is the first column of an invertible matrix.** -/
theorem exists_matrix_col0 (x₀ : Fin (e + 1) → K) (hx : x₀ ≠ 0) :
    ∃ S : Matrix (Fin (e + 1)) (Fin (e + 1)) K, IsUnit S.det ∧ S *ᵥ Pi.single 0 1 = x₀ := by
  obtain ⟨k, hk⟩ : ∃ k, x₀ k ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  refine ⟨(YangN4Lemma13.rowMatrix x₀ k)ᵀ, ?_, ?_⟩
  · rw [Matrix.det_transpose]
    exact YangN4Lemma13.rowMatrix_isUnit x₀ hk
  · rw [Matrix.mulVec_single_one]
    funext i
    simp [YangN4Lemma13.rowMatrix]

/-- The matrix whose columns are `v 0, …, v e`. -/
def colMatrix (v : Fin (e + 1) → Fin (e + 1) → K) : Matrix (Fin (e + 1)) (Fin (e + 1)) K :=
  (Matrix.of v)ᵀ

theorem colMatrix_mulVec_single (v : Fin (e + 1) → Fin (e + 1) → K) (j : Fin (e + 1)) :
    colMatrix v *ᵥ Pi.single j 1 = v j := by
  rw [colMatrix, Matrix.mulVec_single_one]
  rfl

theorem colMatrix_isUnit {v : Fin (e + 1) → Fin (e + 1) → K} (hv : LinearIndependent K v) :
    IsUnit (colMatrix v).det := by
  rw [colMatrix, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_row_iff_isUnit.mp hv

/-- **Every independent pair `(x₀, x₁)` is the pair of the first two columns of an invertible
matrix.** First `x₀` is made the first column (`exists_matrix_col0`); then `S₀⁻¹ x₁ ∉ K e₀` is
completed by `exists_completion` (`N4Basis.lean`). -/
theorem exists_matrix_col01 (x₀ x₁ : Fin (e + 2) → K) (h : LinearIndependent K ![x₀, x₁]) :
    ∃ S : Matrix (Fin (e + 2)) (Fin (e + 2)) K, IsUnit S.det ∧ S *ᵥ Pi.single 0 1 = x₀ ∧
      S *ᵥ Pi.single 1 1 = x₁ := by
  rw [LinearIndependent.pair_iff] at h
  have hx₀ : x₀ ≠ 0 := by
    intro h0
    have := h 1 0 (by simp [h0])
    exact one_ne_zero this.1
  obtain ⟨S₀, hS₀, hS₀e⟩ := exists_matrix_col0 x₀ hx₀
  have hS₀U : IsUnit S₀ := (Matrix.isUnit_iff_isUnit_det S₀).mpr hS₀
  set x₁' := S₀⁻¹ *ᵥ x₁ with hx₁'
  have hback : S₀ *ᵥ x₁' = x₁ := by
    rw [hx₁', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S₀ hS₀, Matrix.one_mulVec]
  have htail : Fin.tail x₁' ≠ 0 := by
    intro ht
    have hx : x₁' = x₁' 0 • (Pi.single 0 1 : Fin (e + 2) → K) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · have := congrFun ht j
        simp only [Fin.tail, Pi.zero_apply] at this
        simp [this, Fin.succ_ne_zero]
    have hlin : x₁ = x₁' 0 • x₀ := by
      rw [← hback]
      conv_lhs => rw [hx]
      rw [Matrix.mulVec_smul, hS₀e]
    have := h (x₁' 0) (-1) (by rw [hlin]; simp)
    exact absurd this.2 (by simp)
  obtain ⟨w, hw0, hw⟩ := exists_completion x₁' htail
  refine ⟨S₀ * colMatrix (Fin.cons (Pi.single 0 1) w), ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact hS₀.mul (colMatrix_isUnit hw)
  · rw [← Matrix.mulVec_mulVec, colMatrix_mulVec_single, Fin.cons_zero, hS₀e]
  · rw [← Matrix.mulVec_mulVec, colMatrix_mulVec_single]
    show S₀ *ᵥ (Fin.cons (Pi.single 0 1) w : Fin (e + 2) → Fin (e + 2) → K) (Fin.succ 0) = x₁
    rw [Fin.cons_succ, hw0, hback]

end Columns

end T425
end YangBounds

#print axioms YangBounds.T425.rebase
#print axioms YangBounds.T425.aform_rebase
#print axioms YangBounds.T425.fv_rebase
#print axioms YangBounds.T425.sn1_iff
#print axioms YangBounds.T425.sn1_rebase_iff
#print axioms YangBounds.T425.sn2_rebase
#print axioms YangBounds.T425.quadPolar_rebase
#print axioms YangBounds.T425.exists_matrix_col0
#print axioms YangBounds.T425.exists_matrix_col01
