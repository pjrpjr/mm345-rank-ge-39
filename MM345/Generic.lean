module

public import MM345.Core
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Generic normalization `(η, u₀)` for `H = P` over an infinite field

No generic hyperplane `H` is needed in `⟨3, 4, 5⟩` since `H = P`. We only choose an affine
column vector `η = (1, t₁, ..., t_{q-1})` and a row `u₀ ∈ K^p` avoiding finitely many proper
Zariski-closed sets:

1. `∀ i, U iᵀ *ᵥ η ≠ 0` (and then `u₀` avoids the `r` proper hyperplanes `u₀ ⬝ᵥ (U iᵀ *ᵥ η) = 0`),
2. `∀ G : Finset (Fin r), ∀ i ∈ G, (U iᵀ *ᵥ η ∈ I_G) → ∀ j, U i j ∈ I_G`,
3. `∀ i, (V i * Fmat t).rank = min (q - 1) (V i).rank`,
4. `∀ J : Finset (Fin r), span {V i : i ∈ J} ≠ ⊤ → ∃ B_J, (∀ i ∈ J, tr(V i * B_J) = 0) ∧ B_J *ᵥ η ≠ 0`.

Then we rescale `U i` by `(m_i(u₀))⁻¹` and `W i` by `m_i(u₀)` so that `m(u₀) = 1`.
-/

namespace MM345

open scoped BigOperators Matrix
open Matrix Module

universe u

variable {K : Type u} [Field K]

/-- On the affine chart `η = (1, t₁, ..., t_{f})`, the column vector `etaVec t : Fin (f + 1) → K`. -/
def etaVec {f : ℕ} (t : Fin f → K) : Fin (f + 1) → K :=
  Fin.cons 1 t

/-- Explicit `(f + 1) × f` matrix whose columns form a basis of `ker (etaVec t)`:
row `0` is `-t`, rows `1..f` form `I_f`. -/
def Fmat {f : ℕ} (t : Fin f → K) : Matrix (Fin (f + 1)) (Fin f) K :=
  Matrix.of fun r c => Fin.cases (-t c) (fun r' => if r' = c then 1 else 0) r

theorem etaVec_vecMul_Fmat {f : ℕ} (t : Fin f → K) :
    etaVec t ᵥ* Fmat t = 0 := by
  ext c
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_succ,
    etaVec, Fmat, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ,
    one_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single c]
  · simp
  · intro r _ hr; simp [hr]
  · simp

theorem Fmat_injective {f : ℕ} (t : Fin f → K) : Function.Injective (Fmat t).mulVec := by
  intro v₁ v₂ h
  ext c
  have hc := congrFun h c.succ
  simp only [Matrix.mulVec, dotProduct, Fmat, Matrix.of_apply, Fin.cases_succ, ite_mul,
    one_mul, zero_mul] at hc
  rw [Finset.sum_eq_single c, Finset.sum_eq_single c] at hc
  · simpa using hc
  · intro k _ hk; simp [Ne.symm hk]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

theorem etaVec_dot_eq_zero_iff {f : ℕ} (t : Fin f → K) (x : Fin (f + 1) → K) :
    etaVec t ⬝ᵥ x = 0 ↔ x ∈ Set.range (Fmat t).mulVec := by
  constructor
  · intro h
    refine ⟨fun c => x c.succ, ?_⟩
    ext r
    refine Fin.cases ?_ (fun r' => ?_) r
    · simp only [Matrix.mulVec, dotProduct, Fmat, Matrix.of_apply, Fin.cases_zero, neg_mul,
        Finset.sum_neg_distrib]
      simp only [dotProduct, Fin.sum_univ_succ, etaVec, Fin.cons_zero, Fin.cons_succ,
        one_mul] at h
      linear_combination -h
    · simp only [Matrix.mulVec, dotProduct, Fmat, Matrix.of_apply, Fin.cases_succ,
        ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single r']
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
  · rintro ⟨v, rfl⟩
    rw [Matrix.dotProduct_mulVec, etaVec_vecMul_Fmat, zero_dotProduct]

/-- A function `f : (Fin d → K) → K` represented by a nonzero polynomial in `MvPolynomial (Fin d) K`. -/
def IsNZPoly {d : ℕ} (f : (Fin d → K) → K) : Prop :=
  ∃ P : MvPolynomial (Fin d) K, P ≠ 0 ∧ ∀ t, MvPolynomial.eval t P = f t

theorem IsNZPoly.mul [Infinite K] {d : ℕ} {f g : (Fin d → K) → K}
    (hf : IsNZPoly f) (hg : IsNZPoly g) : IsNZPoly (fun t => f t * g t) := by
  obtain ⟨P, hP, hPe⟩ := hf
  obtain ⟨Q, hQ, hQe⟩ := hg
  exact ⟨P * Q, mul_ne_zero hP hQ, fun t => by simp [map_mul, hPe, hQe]⟩

theorem IsNZPoly.exists_ne_zero [Infinite K] {d : ℕ} {f : (Fin d → K) → K}
    (hf : IsNZPoly f) : ∃ t, f t ≠ 0 := by
  obtain ⟨P, hP, hPe⟩ := hf
  by_contra h
  push_neg at h
  exact hP (MvPolynomial.funext fun t => by simp [hPe t, h t])

theorem isNZPoly_const {d : ℕ} {c : K} (hc : c ≠ 0) : IsNZPoly (fun _ : Fin d → K => c) :=
  ⟨MvPolynomial.C c, by simpa using hc, fun t => by simp⟩

theorem isNZPoly_affine {d : ℕ} (a : K) (b : Fin d → K)
    (hne : a ≠ 0 ∨ ∃ j, b j ≠ 0) :
    IsNZPoly (fun t : Fin d → K => a + ∑ j : Fin d, b j * t j) := by
  refine ⟨MvPolynomial.C a + ∑ j : Fin d, MvPolynomial.C (b j) * MvPolynomial.X j, ?_,
    fun t => by simp⟩
  intro h0
  rcases hne with ha | ⟨j, hb⟩
  · have := congrArg (MvPolynomial.eval 0) h0; simp at this; exact ha this
  · have h1 := congrArg (MvPolynomial.eval (Pi.single j 1)) h0
    have h2 := congrArg (MvPolynomial.eval 0) h0
    simp [Pi.single_apply] at h1 h2
    rw [h2, zero_add] at h1
    exact hb h1

theorem isNZPoly_det_poly {d k : ℕ} (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin d) K))
    (t₀ : Fin d → K) (hdet : (M.map (MvPolynomial.eval t₀)).det ≠ 0) :
    IsNZPoly (fun t : Fin d → K => (M.map (MvPolynomial.eval t)).det) := by
  refine ⟨M.det, ?_, fun t => by
    rw [show MvPolynomial.eval t M.det = (M.map (MvPolynomial.eval t)).det by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]]⟩
  intro h0
  apply hdet
  have := congrArg (MvPolynomial.eval t₀) h0
  rw [show MvPolynomial.eval t₀ M.det = (M.map (MvPolynomial.eval t₀)).det by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det], map_zero] at this
  exact this

theorem isNZPoly_prod [Infinite K] {d : ℕ} {ι : Type*} (S : Finset ι)
    {f : ι → (Fin d → K) → K} (hf : ∀ i ∈ S, IsNZPoly (f i)) :
    IsNZPoly (fun t => ∏ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isNZPoly_const one_ne_zero
  | @insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.prod_insert ha] using h1.mul h2

/-- The subspace `I_G ⊆ K^p` of vectors `a` such that `a ⊗ η' ∈ span {U_iᵀ : i ∈ G}` for all `η'`. -/
def colIdeal {p q r : ℕ} (U : Fin r → Matrix (Fin q) (Fin p) K) (G : Finset (Fin r)) :
    Submodule K (Fin p → K) where
  carrier := {a | ∀ η' : Fin q → K,
    (Matrix.of fun k j => a k * η' j) ∈
      Submodule.span K ((G : Set (Fin r)).image fun i => (U i)ᵀ)}
  add_mem' {a₁ a₂} h₁ h₂ η' := by
    have : (Matrix.of fun k j => (a₁ + a₂) k * η' j) =
        (Matrix.of fun k j => a₁ k * η' j) + (Matrix.of fun k j => a₂ k * η' j) := by
      ext k j; simp [add_mul]
    rw [this]; exact Submodule.add_mem _ (h₁ η') (h₂ η')
  zero_mem' η' := by
    have : (Matrix.of fun k j => (0 : Fin p → K) k * η' j) = 0 := by ext k j; simp
    rw [this]; exact Submodule.zero_mem _
  smul_mem' c a h η' := by
    have : (Matrix.of fun k j => (c • a) k * η' j) = c • (Matrix.of fun k j => a k * η' j) := by
      ext k j; simp [mul_assoc]
    rw [this]; exact Submodule.smul_mem _ c (h η')

/-- Helper: given a proper subspace `S < (Fin p → K)` and a vector `v ∉ S`, there is a linear
functional vanishing on `S` and nonzero on `v`. -/
theorem exists_linearForm_sep {p : ℕ} (S : Submodule K (Fin p → K)) (v : Fin p → K)
    (hv : v ∉ S) : ∃ φ : (Fin p → K) →ₗ[K] K, (∀ x ∈ S, φ x = 0) ∧ φ v ≠ 0 := by
  let q := S.mkQ
  have hqv : q v ≠ 0 := by
    intro h0; exact hv ((Submodule.Quotient.mk_eq_zero S).mp h0)
  let b := Module.finBasis K ((Fin p → K) ⧸ S)
  obtain ⟨k, hk⟩ : ∃ k, b.repr (q v) k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hqv (by
      have h1 := b.sum_repr (q v)
      have h2 : ∑ i, b.repr (q v) i • b i = 0 := Finset.sum_eq_zero fun i _ => by rw [hall i, zero_smul]
      rw [h2] at h1; exact h1.symm)
  exact ⟨(b.coord k).comp q, fun x hx => by
    simp only [LinearMap.comp_apply, q, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero], hk⟩

/-- For any nonzero matrix `V : Matrix (Fin s) (Fin (f + 1)) K` of rank `k₀` and `k = min f k₀`,
there exists `t : Fin f → K` and a `k × k` submatrix of `V * Fmat t` with nonzero determinant. -/
theorem exists_minor_Fmat [Infinite K] {s f : ℕ} (V : Matrix (Fin s) (Fin (f + 1)) K) :
    let k := min f V.rank
    ∃ (rows : Fin k → Fin s) (cols : Fin k → Fin f) (t : Fin f → K),
      ((V * Fmat t).submatrix rows cols).det ≠ 0 := by
  intro k
  -- Pick `k` linearly independent columns of `V`
  have hk_le : k ≤ V.rank := min_le_right _ _
  have hk_f : k ≤ f := min_le_left _ _
  obtain ⟨S, hS_sub, hS_sp, hS_li⟩ := exists_linearIndependent K (Set.range V.col)
  have hS_fin : S.Finite := (Set.finite_range _).subset hS_sub
  letI : Fintype S := hS_fin.fintype
  have hS_card : k ≤ Fintype.card S := by
    have := finrank_span_eq_card hS_li
    rw [Subtype.range_coe, hS_sp, ← Matrix.rank_eq_finrank_span_cols] at this
    exact hk_le.trans_eq this
  choose g hg using fun x : S => hS_sub x.property
  have hginj : Function.Injective g := fun x y hxy => Subtype.ext (by rw [← hg x, ← hg y, hxy])
  let eqv := (Fintype.equivFin S).symm
  let e : Fin k ↪ Fin (f + 1) :=
    ⟨fun i => g (eqv (Fin.castLE hS_card i)), fun i j hij =>
      Fin.castLE_injective hS_card (eqv.injective (hginj hij))⟩
  have he_li : LinearIndependent K (fun i : Fin k => V.col (e i)) := by
    have hcomp : LinearIndependent K (Subtype.val ∘ fun i : Fin k => eqv (Fin.castLE hS_card i)) :=
      hS_li.comp (fun i : Fin k => eqv (Fin.castLE hS_card i)) (fun i j hij =>
        Fin.castLE_injective hS_card (eqv.injective hij))
    have heq : (Subtype.val ∘ fun i : Fin k => eqv (Fin.castLE hS_card i)) =
        (fun i : Fin k => V.col (e i)) :=
      funext fun i => (hg (eqv (Fin.castLE hS_card i))).symm
    rwa [← heq]
  -- Build `cols : Fin k → Fin f` and `t : Fin f → K` so the `k` columns of `V * Fmat t` are independent!
  have hcols_li : ∃ (cols : Fin k → Fin f) (t : Fin f → K),
      LinearIndependent K (fun i : Fin k => (V * Fmat t).col (cols i)) := by
    by_cases h0 : ∃ i₀ : Fin k, e i₀ = 0
    · obtain ⟨i₀, hi₀⟩ := h0
      -- Since `k ≤ f < f + 1`, there exists `j₀ : Fin f` with `j₀.succ ∉ Set.range e`.
      have hmiss : ∃ j₀ : Fin f, j₀.succ ∉ Set.range e := by
        by_contra hall; push Not at hall
        have hcard : (Finset.univ.image e).card = f + 1 := by
          apply le_antisymm (Finset.card_le_univ _ |>.trans (by simp))
          have hsub : (Finset.univ : Finset (Fin (f + 1))) ⊆ Finset.univ.image e := by
            intro x _
            refine Fin.cases ?_ (fun j => ?_) x
            · exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, hi₀⟩
            · obtain ⟨i, hi⟩ := hall j
              exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_fin] at hc
        rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin] at hcard
        omega
      obtain ⟨j₀, hj₀⟩ := hmiss
      let cols : Fin k → Fin f := fun i =>
        if h : i = i₀ then j₀ else (e i).pred (fun h0 => h (e.injective (h0.trans hi₀.symm)))
      have hcols_succ : ∀ i, i ≠ i₀ → (cols i).succ = e i := fun i hi => by
        simp [cols, hi]
      -- Pick `c ∈ K` avoiding at most one scalar so `V.col j₀.succ - c • V.col 0 ∉ span {V.col (e i) | i ≠ i₀}`!
      let rest : Submodule K (Fin s → K) :=
        Submodule.span K ((fun i : Fin k => V.col (e i)) '' {i | i ≠ i₀})
      have h0_not_mem : V.col 0 ∉ rest := by
        intro hmem
        have hmem' : V.col (e i₀) ∈ Submodule.span K
            ((fun i : Fin k => V.col (e i)) '' {i | i ≠ i₀}) := hi₀ ▸ hmem
        exact he_li.notMem_span_image (s := {i | i ≠ i₀}) (by simp) hmem'
      obtain ⟨φ, hφ_rest, hφ0⟩ := exists_linearForm_sep rest (V.col 0) h0_not_mem
      have hex_c : ∃ c : K, φ (V.col j₀.succ) - c * φ (V.col 0) ≠ 0 := by
        by_cases h : φ (V.col j₀.succ) = 0
        · exact ⟨1, by rw [h]; simpa using hφ0⟩
        · exact ⟨0, by simpa using h⟩
      obtain ⟨c, hc⟩ := hex_c
      let t : Fin f → K := Pi.single j₀ c
      refine ⟨cols, t, ?_⟩
      have hcol_eq : ∀ i : Fin k, (V * Fmat t).col (cols i) =
          if i = i₀ then V.col j₀.succ - c • V.col 0 else V.col (e i) := by
        intro i; ext r
        simp only [Matrix.col_apply, Matrix.mul_apply, Fmat, Matrix.of_apply,
          Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (cols i)]
        · by_cases hi : i = i₀
          · subst hi
            simp only [cols, ↓reduceDIte, t, Pi.single_eq_same, mul_neg, mul_one,
              Matrix.col_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
            ring
          · have hne : cols i ≠ j₀ := fun h => hj₀ ⟨i, (hcols_succ i hi).symm.trans (congrArg Fin.succ h)⟩
            simp only [t, Pi.single_eq_of_ne hne, neg_zero, mul_zero, zero_add, hcols_succ i hi,
              Matrix.col_apply, if_neg hi, ↓reduceIte]
        · intro x _ hx; simp [hx]
        · simp
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : g i₀ • (V.col j₀.succ - c • V.col 0) +
          ∑ i ∈ Finset.univ.erase i₀, g i • V.col (e i) = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hg
        convert hg using 1
        congr 1
        · rw [hcol_eq i₀]; simp
        · refine Finset.sum_congr rfl fun i hi => by
            rw [hcol_eq i, if_neg (Finset.ne_of_mem_erase hi)]
      have hgi0 : g i₀ = 0 := by
        have := congrArg φ hg'
        rw [map_add, map_smul, map_sum, map_zero] at this
        have hsum0 : ∑ i ∈ Finset.univ.erase i₀, φ (g i • V.col (e i)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [map_smul, hφ_rest _ (Submodule.subset_span ⟨i, Finset.ne_of_mem_erase hi, rfl⟩),
              smul_zero]
        rw [hsum0, add_zero, smul_eq_mul, map_sub, map_smul, smul_eq_mul] at this
        exact (mul_eq_zero.mp this).resolve_right hc
      rw [hgi0, zero_smul, zero_add] at hg'
      have hfull : ∑ i : Fin k, g i • V.col (e i) = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hgi0, zero_smul, zero_add]
        exact hg'
      exact Fintype.linearIndependent_iff.mp he_li g hfull
    · push Not at h0
      let cols : Fin k → Fin f := fun i => (e i).pred (h0 i)
      refine ⟨cols, 0, ?_⟩
      have heq_cols : (fun i : Fin k => (V * Fmat (0 : Fin f → K)).col (cols i)) =
          (fun i : Fin k => V.col (e i)) := by
        funext i; ext r
        simp only [Matrix.col_apply, Matrix.mul_apply, Fmat, Matrix.of_apply,
          Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, neg_zero, mul_zero,
          zero_add, mul_ite, mul_one]
        rw [Finset.sum_eq_single (cols i)]
        · simp [cols]
        · intro x _ hx; simp [hx]
        · simp
      rw [heq_cols]; exact he_li
  obtain ⟨cols, t, hli⟩ := hcols_li
  -- Since the `k` columns of `(V * Fmat t).submatrix id cols` are independent, there are `k`
  -- independent rows, giving a nonzero `k × k` determinant!
  let W : Matrix (Fin s) (Fin k) K := (V * Fmat t).submatrix id cols
  have hWrk : W.rank = k := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin k)
  obtain ⟨R, hR_sub, hR_sp, hR_li⟩ := exists_linearIndependent K (Set.range W.row)
  have hR_fin : R.Finite := (Set.finite_range _).subset hR_sub
  letI : Fintype R := hR_fin.fintype
  have hR_card : Fintype.card R = k := by
    have := finrank_span_eq_card hR_li
    rw [Subtype.range_coe, hR_sp, ← Matrix.rank_eq_finrank_span_row, hWrk] at this; exact this.symm
  choose rows' hrows' using fun x : R => hR_sub x.property
  let eqv := (Fintype.equivFinOfCardEq hR_card).symm
  let rows : Fin k → Fin s := fun i => rows' (eqv i)
  refine ⟨rows, cols, t, ?_⟩
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow_li : LinearIndependent K (fun i : Fin k => W.row (rows i)) := by
    have h1 : LinearIndependent K (Subtype.val ∘ eqv) := hR_li.comp eqv eqv.injective
    have heq : (Subtype.val ∘ eqv) = (fun i : Fin k => W.row (rows i)) :=
      funext fun i => (hrows' (eqv i)).symm
    rwa [← heq]
  -- `W.submatrix rows id` has `det = 0`, so its rows are dependent, contradicting `hrow_li`!
  have hdetT : ((W.submatrix rows id)ᵀ).det = 0 := by rw [Matrix.det_transpose]; exact hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  rw [Fintype.linearIndependent_iff] at hrow_li
  exact hw0 (funext (hrow_li w (by
    ext j; simpa [W, Matrix.mulVec, dotProduct, mul_comm] using congrFun hw j)))

/-- Normalized algorithm over `K` (infinite) for `⟨p, f + 1, s⟩`, with `U i ≠ 0, V i ≠ 0, W i ≠ 0`,
column `η = etaVec t`, anchor `u₀`, `m(u₀) = 1`, and all three genericity conditions. -/
structure NormAlgData (K : Type u) [Field K] (p f s r : ℕ) where
  alg : TraceAlg K p (f + 1) s r
  t : Fin f → K
  u₀ : Fin p → K
  nonzero : ∀ i, alg.U i ≠ 0 ∧ alg.V i ≠ 0 ∧ alg.W i ≠ 0
  one_eq : ∀ i, (etaVec t) ⬝ᵥ (alg.U i *ᵥ u₀) = 1
  col_closed : ∀ (G : Finset (Fin r)) (i : Fin r), i ∈ G →
    (alg.U i)ᵀ *ᵥ etaVec t ∈ colIdeal alg.U G →
    ∀ j : Fin (f + 1), (fun k => alg.U i j k) ∈ colIdeal alg.U G
  rank_F : ∀ i : Fin r, (alg.V i * Fmat t).rank = min f (alg.V i).rank
  span_of_supp : ∀ (u : Fin p → K), u ≠ 0 →
    Submodule.span K {V | ∃ i : Fin r, (etaVec t) ⬝ᵥ (alg.U i *ᵥ u) ≠ 0 ∧ V = alg.V i} = ⊤

/-- Existence of a `NormAlgData` from any nonzero-term `TraceAlg` over an infinite field `K`. -/
theorem exists_normAlgData [Infinite K] {p f s r : ℕ}
    (alg : TraceAlg K p (f + 1) s r)
    (hnz : ∀ i, alg.U i ≠ 0 ∧ alg.V i ≠ 0 ∧ alg.W i ≠ 0) :
    Nonempty (NormAlgData K p f s r) := by
  classical
  -- Build ONE nonzero polynomial function on `Fin f → K` covering all 4 conditions!
  -- (1) For each `i`, `U iᵀ *ᵥ etaVec t ≠ 0`
  have h1 : ∀ i : Fin r, ∃ g : (Fin f → K) → K,
      IsNZPoly g ∧ ∀ t, g t ≠ 0 → (alg.U i)ᵀ *ᵥ etaVec t ≠ 0 := by
    intro i
    have hne : ∃ j k, alg.U i j k ≠ 0 := by
      by_contra h; push_neg at h
      exact (hnz i).1 (by ext j k; exact h j k)
    obtain ⟨j₀, k₀, hjk⟩ := hne
    refine ⟨fun t => alg.U i 0 k₀ + ∑ j : Fin f, alg.U i j.succ k₀ * t j,
      isNZPoly_affine _ _ (Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) j₀ hjk),
      fun t ht h0 => ht ?_⟩
    have hk := congrFun h0 k₀
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, etaVec] using hk
  choose g1 hg1_poly hg1_imp using h1
  -- (2) For each `(G, i)` with `∃ j, U i j ∉ colIdeal alg.U G`, avoid `U iᵀ *ᵥ etaVec t ∈ colIdeal`
  have h2 : ∀ (G : Finset (Fin r)) (i : Fin r),
      ∃ g : (Fin f → K) → K, IsNZPoly g ∧ ∀ t, g t ≠ 0 →
        (alg.U i)ᵀ *ᵥ etaVec t ∈ colIdeal alg.U G →
        ∀ j : Fin (f + 1), (fun k => alg.U i j k) ∈ colIdeal alg.U G := by
    intro G i
    by_cases hall : ∀ j : Fin (f + 1), (fun k => alg.U i j k) ∈ colIdeal alg.U G
    · exact ⟨fun _ => 1, isNZPoly_const one_ne_zero, fun _ _ _ => hall⟩
    · push_neg at hall
      obtain ⟨j₀, hj₀⟩ := hall
      obtain ⟨φ, hφ_ker, hφ_ne⟩ := exists_linearForm_sep (colIdeal alg.U G) _ hj₀
      let a := φ (fun k => alg.U i 0 k)
      let b : Fin f → K := fun j => φ (fun k => alg.U i j.succ k)
      have hne : a ≠ 0 ∨ ∃ j, b j ≠ 0 :=
        Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) j₀ hφ_ne
      refine ⟨fun t => a + ∑ j : Fin f, b j * t j, isNZPoly_affine a b hne, fun t ht hmem => ?_⟩
      exfalso; apply ht
      have hvec : (alg.U i)ᵀ *ᵥ etaVec t =
          (fun k => alg.U i 0 k) + ∑ j : Fin f, t j • (fun k => alg.U i j.succ k) := by
        ext k; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, etaVec, mul_comm]
      have h0 := hφ_ker _ hmem
      rw [hvec, map_add, map_sum] at h0
      simpa [a, b, map_smul, smul_eq_mul, mul_comm] using h0
  choose g2 hg2_poly hg2_imp using h2
  -- (3) For each `i`, `(alg.V i * Fmat t).rank = min f (alg.V i).rank`
  have h3 : ∀ i : Fin r, ∃ g : (Fin f → K) → K,
      IsNZPoly g ∧ ∀ t, g t ≠ 0 → (alg.V i * Fmat t).rank = min f (alg.V i).rank := by
    intro i
    obtain ⟨rows, cols, t₀, hdet₀⟩ := exists_minor_Fmat (alg.V i)
    let M : Matrix (Fin (min f (alg.V i).rank)) (Fin (min f (alg.V i).rank))
        (MvPolynomial (Fin f) K) :=
      Matrix.of fun a b =>
        MvPolynomial.C (alg.V i (rows a) 0) * (-MvPolynomial.X (cols b)) +
          MvPolynomial.C (alg.V i (rows a) (cols b).succ)
    have hMeval : ∀ t, M.map (MvPolynomial.eval t) =
        ((alg.V i * Fmat t).submatrix rows cols) := by
      intro t; ext a b
      simp only [Matrix.map_apply, M, Matrix.of_apply, map_add, map_mul, map_neg,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.submatrix_apply, Matrix.mul_apply,
        Fmat, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (cols b)]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    refine ⟨fun t => (M.map (MvPolynomial.eval t)).det,
      isNZPoly_det_poly M t₀ (by rw [hMeval]; exact hdet₀), fun t ht => ?_⟩
    dsimp only at ht
    rw [hMeval] at ht
    apply le_antisymm
    · refine le_min ?_ (Matrix.rank_mul_le_left _ _)
      have h1 : (alg.V i * Fmat t).rank ≤ (Fmat t).rank := Matrix.rank_mul_le_right _ _
      have h2 : (Fmat t).rank ≤ f := by
        rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
        exact (Submodule.finrank_le _).trans (by rw [Module.finrank_pi, Fintype.card_fin])
      exact h1.trans h2
    · -- Nonzero `(k × k)` minor gives `rank ≥ k`!
      have hli : LinearIndependent K
          (fun b => ((alg.V i * Fmat t).submatrix rows cols).col b) := by
        rw [Fintype.linearIndependent_iff]
        intro v hv
        by_contra hne
        push Not at hne
        have hv0 : v ≠ 0 := fun h0 => let ⟨b, hb⟩ := hne; hb (congrFun h0 b)
        exact ht (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, by
          ext a; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv a⟩)
      have hsub_rk : min f (alg.V i).rank ≤ ((alg.V i * Fmat t).submatrix rows cols).rank := by
        have h := finrank_span_eq_card hli
        have hcard : Fintype.card (Fin (min f (alg.V i).rank)) = min f (alg.V i).rank := Fintype.card_fin _
        exact hcard.symm.trans_le (h.symm.trans_le (le_of_eq (Matrix.rank_eq_finrank_span_cols _).symm))
      have hle_orig : ((alg.V i * Fmat t).submatrix rows cols).rank ≤ (alg.V i * Fmat t).rank := by
        have h1 : ((alg.V i * Fmat t).submatrix rows id).rank ≤ (alg.V i * Fmat t).rank := by
          rw [show ((alg.V i * Fmat t).submatrix rows id).rank = _ from Matrix.rank_eq_finrank_span_row _,
              show (alg.V i * Fmat t).rank = _ from Matrix.rank_eq_finrank_span_row _]
          exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨a, ha⟩ => ⟨rows a, ha⟩)
        have h2 : ((alg.V i * Fmat t).submatrix rows cols).rank ≤
            ((alg.V i * Fmat t).submatrix rows id).rank := by
          rw [show ((alg.V i * Fmat t).submatrix rows cols).rank = _ from Matrix.rank_eq_finrank_span_cols _,
              show ((alg.V i * Fmat t).submatrix rows id).rank = _ from Matrix.rank_eq_finrank_span_cols _]
          exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨b, hb⟩ => ⟨cols b, hb⟩)
        exact h2.trans h1
      exact hsub_rk.trans hle_orig
  choose g3 hg3_poly hg3_imp using h3
  -- (4) For each `J : Finset (Fin r)` whose `V_i` fail to span `⊤`, pick nonzero `B_J`
  -- orthogonal to `{V_i : i ∈ J}`, and avoid `etaVec t ᵥ* B_J = 0`!
  have h4 : ∀ J : Finset (Fin r),
      ∃ g : (Fin f → K) → K, IsNZPoly g ∧ ∀ t, g t ≠ 0 →
        Submodule.span K ((J : Set (Fin r)).image alg.V) ≠ ⊤ →
        ∃ B : Matrix (Fin (f + 1)) (Fin s) K,
          (∀ i ∈ J, (alg.V i * B).trace = 0) ∧ etaVec t ᵥ* B ≠ 0 := by
    intro J
    by_cases htop : Submodule.span K ((J : Set (Fin r)).image alg.V) = ⊤
    · exact ⟨fun _ => 1, isNZPoly_const one_ne_zero, fun _ _ h => absurd htop h⟩
    · let S_J : Submodule K (Matrix (Fin s) (Fin (f + 1)) K) :=
        Submodule.span K ((J : Set (Fin r)).image alg.V)
      obtain ⟨M₀, hM₀⟩ : ∃ M₀ : Matrix (Fin s) (Fin (f + 1)) K, M₀ ∉ S_J := by
        by_contra h; push Not at h
        exact htop (eq_top_iff.mpr fun M _ => h M)
      let eMat : Matrix (Fin s) (Fin (f + 1)) K ≃ₗ[K] (Fin (s * (f + 1)) → K) := {
        toFun := fun M idx => M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
        invFun := fun v => Matrix.of fun a b => v (finProdFinEquiv (a, b))
        left_inv := fun M => by
          ext a b; exact congrArg (fun p => M p.1 p.2) (finProdFinEquiv.symm_apply_apply (a, b))
        right_inv := fun v => funext fun idx => congrArg v (finProdFinEquiv.apply_symm_apply idx)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      obtain ⟨φ, hφ_ker, hφ_ne⟩ := exists_linearForm_sep
        (S_J.map eMat.toLinearMap) (eMat M₀) (fun ⟨M, hM, heq⟩ => hM₀ (eMat.injective heq ▸ hM))
      let ψ : Matrix (Fin s) (Fin (f + 1)) K →ₗ[K] K := φ.comp eMat.toLinearMap
      let B : Matrix (Fin (f + 1)) (Fin s) K := reprMatrix ψ
      have hB_tr : ∀ M, (M * B).trace = ψ M := fun M => by
        rw [Matrix.trace_mul_comm]; exact trace_reprMatrix_mul ψ M
      have hB_zero : ∀ i ∈ J, (alg.V i * B).trace = 0 := fun i hi => by
        rw [hB_tr]; exact hφ_ker (eMat (alg.V i)) ⟨alg.V i, Submodule.subset_span ⟨i, hi, rfl⟩, rfl⟩
      have hB_ne : B ≠ 0 := by
        intro h0; apply hφ_ne
        have := hB_tr M₀; rw [h0, Matrix.mul_zero, Matrix.trace_zero] at this
        exact this.symm
      obtain ⟨j₀, k₀, hjk⟩ : ∃ j k, B j k ≠ 0 := by
        by_contra h; push Not at h; exact hB_ne (by ext j k; exact h j k)
      let a := B 0 k₀
      let b : Fin f → K := fun j => B j.succ k₀
      have hne : a ≠ 0 ∨ ∃ j, b j ≠ 0 :=
        Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) j₀ hjk
      refine ⟨fun t => a + ∑ j : Fin f, b j * t j, isNZPoly_affine a b hne,
        fun t ht _ => ⟨B, hB_zero, fun h0 => ht ?_⟩⟩
      have hk := congrFun h0 k₀
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at hk
      simp only [etaVec, Fin.cons_zero, Fin.cons_succ, one_mul, Pi.zero_apply] at hk
      have hs : ∑ j : Fin f, t j * B j.succ k₀ = ∑ j : Fin f, b j * t j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hs] at hk
      exact hk
  choose g4 hg4_poly hg4_imp using h4
  -- Combine all four families into ONE nonzero polynomial!
  let G_all (t : Fin f → K) : K :=
    (∏ i : Fin r, g1 i t) *
    (∏ G : Finset (Fin r), ∏ i : Fin r, g2 G i t) *
    (∏ i : Fin r, g3 i t) *
    (∏ J : Finset (Fin r), g4 J t)
  have hG_poly : IsNZPoly G_all :=
    (((isNZPoly_prod Finset.univ fun i _ => hg1_poly i).mul
      (isNZPoly_prod Finset.univ fun G _ =>
        isNZPoly_prod Finset.univ fun i _ => hg2_poly G i)).mul
      (isNZPoly_prod Finset.univ fun i _ => hg3_poly i)).mul
      (isNZPoly_prod Finset.univ fun J _ => hg4_poly J)
  obtain ⟨t, ht⟩ := hG_poly.exists_ne_zero
  have ht1 : ∀ i, g1 i t ≠ 0 := by
    intro i h0; apply ht
    have hp0 : ∏ i' : Fin r, g1 i' t = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
    simp only [G_all, hp0, zero_mul]
  have ht2 : ∀ G i, g2 G i t ≠ 0 := by
    intro G i h0; apply ht
    have hG0 : ∏ i' : Fin r, g2 G i' t = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
    have hp0 : ∏ G' : Finset (Fin r), ∏ i' : Fin r, g2 G' i' t = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ G) hG0
    simp only [G_all, hp0, mul_zero, zero_mul]
  have ht3 : ∀ i, g3 i t ≠ 0 := by
    intro i h0; apply ht
    have hp0 : ∏ i' : Fin r, g3 i' t = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
    simp only [G_all, hp0, mul_zero, zero_mul]
  have ht4 : ∀ J, g4 J t ≠ 0 := by
    intro J h0; apply ht
    have hp0 : ∏ J' : Finset (Fin r), g4 J' t = 0 := Finset.prod_eq_zero (Finset.mem_univ J) h0
    simp only [G_all, hp0, mul_zero]
  -- Pick `u₀ : Fin p → K` with `∀ i, etaVec t ⬝ᵥ (alg.U i *ᵥ u₀) ≠ 0`!
  have hu_poly : IsNZPoly (fun u : Fin p → K => ∏ i : Fin r, (etaVec t ⬝ᵥ (alg.U i *ᵥ u))) := by
    refine isNZPoly_prod Finset.univ fun i _ => ?_
    have hne : (alg.U i)ᵀ *ᵥ etaVec t ≠ 0 := hg1_imp i t (ht1 i)
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
    refine ⟨∑ k : Fin p, MvPolynomial.C (((alg.U i)ᵀ *ᵥ etaVec t) k) * MvPolynomial.X k, ?_,
      fun u => by
        simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring⟩
    intro h0
    have := congrArg (MvPolynomial.eval (Pi.single k₀ 1)) h0
    simp [Pi.single_apply] at this
    exact hk₀ this
  obtain ⟨u₀, hu₀⟩ := hu_poly.exists_ne_zero
  have hm0 : ∀ i : Fin r, etaVec t ⬝ᵥ (alg.U i *ᵥ u₀) ≠ 0 := fun i hi =>
    hu₀ (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  let c (i : Fin r) : K := etaVec t ⬝ᵥ (alg.U i *ᵥ u₀)
  -- Rescale `U i ↦ (c i)⁻¹ • U i` and `W i ↦ c i • W i` (preserves spans, ideals, ranks, correctness!)
  let alg' : TraceAlg K p (f + 1) s r := {
    U := fun i => (c i)⁻¹ • alg.U i
    V := alg.V
    W := fun i => c i • alg.W i
    correct := fun A B C => by
      rw [alg.correct A B C]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul]
      have hci : c i ≠ 0 := hm0 i
      field_simp [hci]
  }
  have hcol_eq : ∀ G : Finset (Fin r), colIdeal alg'.U G = colIdeal alg.U G := by
    intro G
    have hsp : Submodule.span K ((G : Set (Fin r)).image fun i => (alg'.U i)ᵀ) =
        Submodule.span K ((G : Set (Fin r)).image fun i => (alg.U i)ᵀ) := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, hi, rfl⟩
        show ((c i)⁻¹ • alg.U i)ᵀ ∈ _
        rw [Matrix.transpose_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, hi, rfl⟩
        have h1 : (alg.U i)ᵀ = c i • (alg'.U i)ᵀ := by
          dsimp only [alg']
          rw [Matrix.transpose_smul, smul_smul, mul_inv_cancel₀ (show c i ≠ 0 from hm0 i), one_smul]
        show (alg.U i)ᵀ ∈ Submodule.span K ((G : Set (Fin r)).image fun i => (alg'.U i)ᵀ)
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    ext a; simp only [colIdeal, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq, hsp]
  refine ⟨{
    alg := alg'
    t := t
    u₀ := u₀
    nonzero := fun i => ⟨smul_ne_zero (inv_ne_zero (hm0 i)) (hnz i).1, (hnz i).2.1,
      smul_ne_zero (hm0 i) (hnz i).2.2⟩
    one_eq := fun i => by
      simp only [alg', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact inv_mul_cancel₀ (hm0 i)
    col_closed := fun G i hi hmem j => by
      rw [hcol_eq] at hmem ⊢
      have hmem' : (alg.U i)ᵀ *ᵥ etaVec t ∈ colIdeal alg.U G := by
        have h1 : (alg'.U i)ᵀ *ᵥ etaVec t = (c i)⁻¹ • ((alg.U i)ᵀ *ᵥ etaVec t) := by
          simp [alg', Matrix.transpose_smul, Matrix.smul_mulVec]
        rw [h1] at hmem
        have := (colIdeal alg.U G).smul_mem (c i) hmem
        rwa [smul_smul, mul_inv_cancel₀ (hm0 i), one_smul] at this
      have hj := hg2_imp G i t (ht2 G i) hmem' j
      have : (fun k => alg'.U i j k) = (c i)⁻¹ • (fun k => alg.U i j k) := rfl
      rw [this]; exact (colIdeal alg.U G).smul_mem _ hj
    rank_F := fun i => hg3_imp i t (ht3 i)
    span_of_supp := fun u hu => by
      let J : Finset (Fin r) := Finset.univ.filter fun i => etaVec t ⬝ᵥ (alg'.U i *ᵥ u) ≠ 0
      have hset : {V | ∃ i : Fin r, etaVec t ⬝ᵥ (alg'.U i *ᵥ u) ≠ 0 ∧ V = alg'.V i} =
          (J : Set (Fin r)).image alg.V := by
        ext V; simp [J, alg', eq_comm]
      rw [hset]
      by_contra hntop
      obtain ⟨B, hB_zero, hB_eta⟩ := hg4_imp J t (ht4 J) hntop
      let A : Matrix (Fin p) (Fin (f + 1)) K := Matrix.of fun k j => u k * etaVec t j
      have htrA : ∀ i, (alg'.U i * A).trace = etaVec t ⬝ᵥ (alg'.U i *ᵥ u) := fun i => by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, A, Matrix.of_apply,
          dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      have hrhs : A * B = 0 := by
        rw [alg'.mul_eq]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i ∈ J
        · rw [hB_zero i hi, mul_zero, zero_smul]
        · have h0 : etaVec t ⬝ᵥ (alg'.U i *ᵥ u) = 0 := by
            simpa [J] using hi
          rw [htrA i, h0, zero_mul, zero_smul]
      obtain ⟨k₁, hk₁⟩ := Function.ne_iff.mp hu
      obtain ⟨a₁, ha₁⟩ := Function.ne_iff.mp hB_eta
      have hentry : (A * B) k₁ a₁ = u k₁ * (etaVec t ᵥ* B) a₁ := by
        simp only [Matrix.mul_apply, A, Matrix.of_apply, Matrix.vecMul, dotProduct,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrhs, Matrix.zero_apply] at hentry
      exact mul_ne_zero hk₁ ha₁ hentry.symm
  }⟩

end MM345
