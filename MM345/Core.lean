module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Field.Defs
public import YangBounds.Basic

@[expose] public section

/-!
# Core definitions for `R_K(⟨3,4,5⟩) ≥ 39`: trace-cycle form, growth, split flattening

Self-contained definitions and elementary lemmas over any field `K` (arbitrary characteristic).
-/

namespace MM345

open scoped BigOperators Matrix
open Module Matrix YangBounds

universe u v

/-! ## 1. Trace-cycle representation of a matrix multiplication algorithm -/

/-- Trace-cycle representation of a bilinear algorithm of length `r` for `⟨p, q, s⟩`:
`tr(C * (A * B)) = ∑ i, tr(U i * A) * tr(V i * B) * tr(W i * C)` for all `A ∈ K^{p×q}`,
`B ∈ K^{q×s}`, `C ∈ K^{s×p}`. -/
structure TraceAlg (K : Type u) [Field K] (p q s r : ℕ) where
  U : Fin r → Matrix (Fin q) (Fin p) K
  V : Fin r → Matrix (Fin s) (Fin q) K
  W : Fin r → Matrix (Fin p) (Fin s) K
  correct : ∀ (A : Matrix (Fin p) (Fin q) K) (B : Matrix (Fin q) (Fin s) K)
      (C : Matrix (Fin s) (Fin p) K),
    (C * (A * B)).trace =
      ∑ i : Fin r, (U i * A).trace * (V i * B).trace * (W i * C).trace

variable {K : Type u} [Field K] {p q s r : ℕ}

/-- Matrix representing a linear form `φ : Matrix (Fin a) (Fin b) K →ₗ[K] K` via the trace pairing
`A ↦ tr(M * A)`. -/
def reprMatrix {a b : ℕ} (φ : Matrix (Fin a) (Fin b) K →ₗ[K] K) : Matrix (Fin b) (Fin a) K :=
  Matrix.of fun j i => φ (unitMatrix i j)

theorem trace_reprMatrix_mul {a b : ℕ} (φ : Matrix (Fin a) (Fin b) K →ₗ[K] K)
    (A : Matrix (Fin a) (Fin b) K) :
    (reprMatrix φ * A).trace = φ A := by
  have hA : A = ∑ i : Fin a, ∑ j : Fin b, A i j • unitMatrix i j := by
    ext i' j'
    simp only [Matrix.sum_apply, Matrix.smul_apply, unitMatrix, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i']
    · rw [Finset.sum_eq_single j']
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero; intro j _
      simp [Ne.symm hi]
    · simp
  conv_rhs => rw [hA]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    reprMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Convert a `YangBounds.BilinearAlgorithm` into a `TraceAlg`. -/
def TraceAlg.ofBilinear (alg : BilinearAlgorithm K p q s r) : TraceAlg K p q s r where
  U i := reprMatrix (alg.alpha i)
  V i := reprMatrix (alg.beta i)
  W i := alg.coeff i
  correct A B C := by
    have h1 := alg.correct A B
    rw [Matrix.trace_mul_comm C (A * B), h1, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_reprMatrix_mul, trace_reprMatrix_mul]

/-- Convert a `TraceAlg` back into a `YangBounds.BilinearAlgorithm`. -/
def TraceAlg.toBilinear (alg : TraceAlg K p q s r) : BilinearAlgorithm K p q s r where
  alpha i := {
    toFun := fun A => (alg.U i * A).trace
    map_add' := fun A₁ A₂ => by rw [Matrix.mul_add, Matrix.trace_add]
    map_smul' := fun c A => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; rfl
  }
  beta i := {
    toFun := fun B => (alg.V i * B).trace
    map_add' := fun B₁ B₂ => by rw [Matrix.mul_add, Matrix.trace_add]
    map_smul' := fun c B => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; rfl
  }
  coeff i := alg.W i
  correct A B := by
    ext i k
    have h := alg.correct A B (unitMatrix k i)
    have hl : (unitMatrix k i * (A * B)).trace = (A * B) i k := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Matrix.of_apply,
        ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      · intro l _ hl
        apply Finset.sum_eq_zero; intro j _; simp [hl]
      · simp
    rw [hl] at h
    rw [h, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
    have hr : (alg.W t * unitMatrix k i).trace = alg.W t i k := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Matrix.of_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      · intro l _ hl
        apply Finset.sum_eq_zero; intro j _; simp [hl]
      · simp
    rw [hr]

/-- Scalar extension of a `TraceAlg` along a field homomorphism `K →+* L`. -/
def TraceAlg.mapRing {L : Type v} [Field L] (f : K →+* L) (alg : TraceAlg K p q s r) :
    TraceAlg L p q s r where
  U i := (alg.U i).map f
  V i := (alg.V i).map f
  W i := (alg.W i).map f
  correct A B C := by
    have key : ∀ (i₀ : Fin p) (j₀ : Fin q) (j₁ : Fin q) (k₁ : Fin s)
        (k₂ : Fin s) (i₂ : Fin p),
        (unitMatrix (K := L) k₂ i₂ * (unitMatrix (K := L) i₀ j₀ * unitMatrix (K := L) j₁ k₁)).trace =
          ∑ t : Fin r,
            ((alg.U t).map f * unitMatrix (K := L) i₀ j₀).trace *
            ((alg.V t).map f * unitMatrix (K := L) j₁ k₁).trace *
            ((alg.W t).map f * unitMatrix (K := L) k₂ i₂).trace := by
      intro i₀ j₀ j₁ k₁ k₂ i₂
      have hk := congrArg f (alg.correct (unitMatrix (K := K) i₀ j₀) (unitMatrix (K := K) j₁ k₁) (unitMatrix (K := K) k₂ i₂))
      have htr : ∀ {a b : ℕ} (M : Matrix (Fin b) (Fin a) K) (x : Fin a) (y : Fin b),
          f (M * unitMatrix (K := K) x y).trace = (M.map f * unitMatrix (K := L) x y).trace := by
        intro a b M x y
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Matrix.of_apply,
          Matrix.map_apply, map_sum, map_mul, apply_ite f, map_one, map_zero]
      simp only [map_sum, map_mul, htr] at hk
      rw [← hk]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Matrix.of_apply,
        map_sum, map_mul, apply_ite f, map_one, map_zero]
    have hA : A = ∑ i₀, ∑ j₀, A i₀ j₀ • unitMatrix i₀ j₀ := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, unitMatrix, Matrix.of_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]; simp; (intro j _ hj; simp [Ne.symm hj]); simp
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
      · simp
    have hB : B = ∑ j₁, ∑ k₁, B j₁ k₁ • unitMatrix j₁ k₁ := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, unitMatrix, Matrix.of_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]; simp; (intro j _ hj; simp [Ne.symm hj]); simp
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
      · simp
    have hC : C = ∑ k₂, ∑ i₂, C k₂ i₂ • unitMatrix k₂ i₂ := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, unitMatrix, Matrix.of_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]; simp; (intro j _ hj; simp [Ne.symm hj]); simp
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
      · simp
    conv_lhs => rw [hA, hB, hC]
    conv_rhs => rw [hA, hB, hC]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    simp_rw [key, Finset.mul_sum]
    let Lidx := (Fin q × Fin s) × (Fin p × Fin q) × (Fin s × Fin p)
    let Ridx := (Fin s × Fin p) × (Fin q × Fin s) × (Fin p × Fin q)
    let eLR : Lidx × Fin r ≃ Fin r × Ridx := {
      toFun := fun ⟨⟨⟨j₁, k₁⟩, ⟨i₀, j₀⟩, ⟨k₂, i₂⟩⟩, t⟩ => ⟨t, ⟨⟨k₂, i₂⟩, ⟨j₁, k₁⟩, ⟨i₀, j₀⟩⟩⟩
      invFun := fun ⟨t, ⟨⟨k₂, i₂⟩, ⟨j₁, k₁⟩, ⟨i₀, j₀⟩⟩⟩ => ⟨⟨⟨j₁, k₁⟩, ⟨i₀, j₀⟩, ⟨k₂, i₂⟩⟩, t⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
    }
    have hL : (∑ j₁, ∑ k₁, ∑ i₀, ∑ j₀, ∑ k₂, ∑ i₂, ∑ t : Fin r,
        B j₁ k₁ * (A i₀ j₀ * (C k₂ i₂ *
          (((alg.U t).map f * unitMatrix i₀ j₀).trace *
           ((alg.V t).map f * unitMatrix j₁ k₁).trace *
           ((alg.W t).map f * unitMatrix k₂ i₂).trace)))) =
      ∑ x : Lidx × Fin r,
        B x.1.1.1 x.1.1.2 * (A x.1.2.1.1 x.1.2.1.2 * (C x.1.2.2.1 x.1.2.2.2 *
          (((alg.U x.2).map f * unitMatrix x.1.2.1.1 x.1.2.1.2).trace *
           ((alg.V x.2).map f * unitMatrix x.1.1.1 x.1.1.2).trace *
           ((alg.W x.2).map f * unitMatrix x.1.2.2.1 x.1.2.2.2).trace))) := by
      simp only [Lidx, Fintype.sum_prod_type]
    have hR : (∑ t : Fin r, ∑ k₂, ∑ i₂, ∑ j₁, ∑ k₁, ∑ i₀, ∑ j₀,
        A i₀ j₀ * ((alg.U t).map f * unitMatrix i₀ j₀).trace *
        (B j₁ k₁ * ((alg.V t).map f * unitMatrix j₁ k₁).trace) *
        (C k₂ i₂ * ((alg.W t).map f * unitMatrix k₂ i₂).trace)) =
      ∑ y : Fin r × Ridx,
        A y.2.2.2.1 y.2.2.2.2 * ((alg.U y.1).map f * unitMatrix y.2.2.2.1 y.2.2.2.2).trace *
        (B y.2.2.1.1 y.2.2.1.2 * ((alg.V y.1).map f * unitMatrix y.2.2.1.1 y.2.2.1.2).trace) *
        (C y.2.1.1 y.2.1.2 * ((alg.W y.1).map f * unitMatrix y.2.1.1 y.2.1.2).trace) := by
      simp only [Ridx, Fintype.sum_prod_type]
    exact hL.trans ((Fintype.sum_equiv eLR _ _ fun ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => by
      dsimp only [eLR, Equiv.coe_fn_mk]; ring).trans hR.symm)

/-- Cyclic rotation `⟨p, q, s⟩ → ⟨q, s, p⟩`. -/
def TraceAlg.rotate (alg : TraceAlg K p q s r) : TraceAlg K q s p r where
  U := alg.V
  V := alg.W
  W := alg.U
  correct B C A := by
    have h := alg.correct A B C
    have hl : (A * (B * C)).trace = (C * (A * B)).trace := by
      rw [Matrix.trace_mul_comm A (B * C), Matrix.mul_assoc, Matrix.trace_mul_comm B (C * A)]
      simp only [Matrix.mul_assoc]
    rw [hl, h]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- Transpose symmetry `⟨p, q, s⟩ → ⟨s, q, p⟩`. -/
def TraceAlg.transp (alg : TraceAlg K p q s r) : TraceAlg K s q p r where
  U i := (alg.V i)ᵀ
  V i := (alg.U i)ᵀ
  W i := (alg.W i)ᵀ
  correct Bt At Ct := by
    have h := alg.correct Atᵀ Btᵀ Ctᵀ
    have htr : ∀ {a b : ℕ} (M : Matrix (Fin b) (Fin a) K) (X : Matrix (Fin a) (Fin b) K),
        (Mᵀ * Xᵀ).trace = (M * X).trace := by
      intro a b M X
      rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
    have hl : (Ct * (Bt * At)).trace = (Ctᵀ * (Atᵀ * Btᵀ)).trace := by
      rw [← Matrix.trace_transpose (Ct * (Bt * At)), Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.trace_mul_comm (Atᵀ * Btᵀ) Ctᵀ]
    have htr_at : ∀ i, ((alg.V i)ᵀ * Bt).trace = (alg.V i * Btᵀ).trace := fun i => by
      simpa using htr (alg.V i) Btᵀ
    have htr_bt : ∀ i, ((alg.U i)ᵀ * At).trace = (alg.U i * Atᵀ).trace := fun i => by
      simpa using htr (alg.U i) Atᵀ
    have htr_ct : ∀ i, ((alg.W i)ᵀ * Ct).trace = (alg.W i * Ctᵀ).trace := fun i => by
      simpa using htr (alg.W i) Ctᵀ
    rw [hl, h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [htr_at i, htr_bt i, htr_ct i]; ring

/-- Remove all zero terms (`U i = 0 ∨ V i = 0 ∨ W i = 0`). -/
noncomputable def TraceAlg.removeZero (alg : TraceAlg K p q s r) :
    Σ r', { alg' : TraceAlg K p q s r' //
      r' ≤ r ∧ ∀ i, alg'.U i ≠ 0 ∧ alg'.V i ≠ 0 ∧ alg'.W i ≠ 0 } := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun i =>
    alg.U i ≠ 0 ∧ alg.V i ≠ 0 ∧ alg.W i ≠ 0
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card, ⟨{
    U := fun i => alg.U (e i).val
    V := fun i => alg.V (e i).val
    W := fun i => alg.W (e i).val
    correct := fun A B C => by
      rw [alg.correct A B C]
      have hsub : ∑ i ∈ S, (alg.U i * A).trace * (alg.V i * B).trace * (alg.W i * C).trace =
          ∑ i : Fin r, (alg.U i * A).trace * (alg.V i * B).trace * (alg.W i * C).trace := by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro i _ hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
          not_not] at hi
        rcases hi with h | h | h <;> simp [h]
      rw [← hsub, ← Finset.sum_coe_sort S]
      exact (Equiv.sum_comp e _).symm
  }, by simpa using Finset.card_le_univ S, fun i => (Finset.mem_filter.mp (e i).property).2⟩⟩

/-! ## 2. Trace-cycle basic identities -/

/-- Exact matrix form of the first cycle: `A * B = ∑ i, tr(U i * A) * tr(V i * B) • W i`. -/
theorem TraceAlg.mul_eq (alg : TraceAlg K p q s r)
    (A : Matrix (Fin p) (Fin q) K) (B : Matrix (Fin q) (Fin s) K) :
    A * B = ∑ i : Fin r, ((alg.U i * A).trace * (alg.V i * B).trace) • alg.W i :=
  alg.toBilinear.correct A B

/-- Matrix form of the second cycle: `B * C = ∑ i, tr(V i * B) * tr(W i * C) • U i`. -/
theorem TraceAlg.mul_eq_second (alg : TraceAlg K p q s r)
    (B : Matrix (Fin q) (Fin s) K) (C : Matrix (Fin s) (Fin p) K) :
    B * C = ∑ i : Fin r, ((alg.V i * B).trace * (alg.W i * C).trace) • alg.U i :=
  alg.rotate.mul_eq B C

/-- Matrix form of the third cycle: `C * A = ∑ i, tr(W i * C) * tr(U i * A) • V i`. -/
theorem TraceAlg.mul_eq_third (alg : TraceAlg K p q s r)
    (C : Matrix (Fin s) (Fin p) K) (A : Matrix (Fin p) (Fin q) K) :
    C * A = ∑ i : Fin r, ((alg.W i * C).trace * (alg.U i * A).trace) • alg.V i :=
  alg.rotate.rotate.mul_eq C A

/-- Each coefficient map `A ↦ (i ↦ tr(U i * A))` is injective (when `q, s ≥ 1`). -/
theorem TraceAlg.alpha_injective (alg : TraceAlg K p q s r) (hs : 0 < s)
    (A : Matrix (Fin p) (Fin q) K) (h : ∀ i, (alg.U i * A).trace = 0) : A = 0 := by
  ext a b
  have hk : Fin s := ⟨0, hs⟩
  have h1 := congrFun (congrFun (alg.mul_eq A (unitMatrix b hk)) a) hk
  simp only [Matrix.sum_apply, h, zero_mul, zero_smul,
    Matrix.mul_apply, unitMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero] at h1
  rw [Finset.sum_eq_single b] at h1
  · simpa using h1
  · intro j _ hj; simp [hj]
  · simp

theorem TraceAlg.beta_injective (alg : TraceAlg K p q s r) (hp : 0 < p)
    (B : Matrix (Fin q) (Fin s) K) (h : ∀ i, (alg.V i * B).trace = 0) : B = 0 :=
  alg.rotate.alpha_injective hp B h

theorem TraceAlg.gamma_injective (alg : TraceAlg K p q s r) (hq : 0 < q)
    (C : Matrix (Fin s) (Fin p) K) (h : ∀ i, (alg.W i * C).trace = 0) : C = 0 :=
  alg.rotate.rotate.alpha_injective hq C h

/-! ## 3. Trivial rank-1 bound and split flattening (`eq:split`) -/

/-- `R_K(⟨1, q, s⟩) ≥ q * s`. -/
theorem TraceAlg.one_mul_lb (alg : TraceAlg K 1 q s r) : q * s ≤ r := by
  let φ : Matrix (Fin q) (Fin s) K →ₗ[K] (Fin r → K) := {
    toFun := fun B i => (alg.V i * B).trace
    map_add' := fun B₁ B₂ => by ext i; rw [Matrix.mul_add, Matrix.trace_add]; rfl
    map_smul' := fun c B => by ext i; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; rfl
  }
  have hinj : Function.Injective φ := by
    intro B₁ B₂ h
    exact sub_eq_zero.mp (alg.beta_injective (by decide) (B₁ - B₂) fun i => by
      have hi := congrFun h i
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hi
      rw [Matrix.mul_sub, Matrix.trace_sub, hi, sub_self])
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_matrix, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hle
  simpa using hle

/-- `∑ i, rank (V i) ≥ p * q * s` (`eq:split` in Peng–Wu). -/
theorem TraceAlg.split_flattening (alg : TraceAlg K p q s r) :
    p * q * s ≤ ∑ i : Fin r, (alg.V i).rank := by
  let ιR := Fin q × Fin s × Fin p
  let ιC := Fin p × Fin q × Fin s
  let M : Matrix ιR ιC K := Matrix.of fun ⟨c, k, g⟩ ⟨a, b, d⟩ =>
    (unitMatrix (K := K) k g * (unitMatrix (K := K) a b * unitMatrix (K := K) c d)).trace
  let e : ιR ≃ ιC := {
    toFun := fun ⟨c, k, g⟩ => (g, c, k)
    invFun := fun ⟨a, b, d⟩ => (b, d, a)
    left_inv := fun ⟨_, _, _⟩ => rfl
    right_inv := fun ⟨_, _, _⟩ => rfl
  }
  have hM_perm : M = Matrix.of fun x y => if y = e x then (1 : K) else 0 := by
    ext ⟨c, k, g⟩ ⟨a, b, d⟩
    simp only [M, e, Matrix.of_apply, Equiv.coe_fn_mk]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Matrix.of_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single g]
      · rw [Finset.sum_eq_single b]
        · by_cases h1 : a = g <;> by_cases h2 : b = c <;> by_cases h3 : d = k <;>
            simp_all [eq_comm] <;>
            exact fun h => by injection h with _ h'; injection h' <;> contradiction
        · intro x _ hx; simp [hx]
        · simp
      · intro x _ hx; simp [hx]
      · simp
    · intro x _ hx
      simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
    · simp
  have hM_rank : M.rank = p * q * s := by
    have hcols : LinearIndependent K (fun x : ιR => M.col (e x)) := by
      rw [Fintype.linearIndependent_iff]
      intro f hf x
      have hx := congrFun hf x
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, hM_perm, Matrix.of_apply,
        smul_eq_mul, Pi.zero_apply] at hx
      rw [Finset.sum_eq_single x] at hx
      · simpa using hx
      · intro y _ hy
        have : e y ≠ e x := fun h => hy (e.injective h)
        simp [this]
      · simp
    have hcard : Fintype.card ιR = p * q * s := by
      simp [ιR, Fintype.card_prod, Fintype.card_fin]; ring
    have hle : M.rank ≤ Fintype.card ιR := by
      rw [Matrix.rank_eq_finrank_span_row]
      exact (Submodule.finrank_le _).trans (by
        rw [Module.finrank_pi]
        simp [ιR, ιC, Fintype.card_prod, Fintype.card_fin]; ring_nf; exact le_rfl)
    have hge : Fintype.card ιR ≤ M.rank := by
      rw [Matrix.rank_eq_finrank_span_cols]
      have hsub : Submodule.span K (Set.range fun x : ιR => M.col (e x)) ≤
          Submodule.span K (Set.range M.col) :=
        Submodule.span_mono fun _ ⟨x, hx⟩ => ⟨e x, hx⟩
      calc Fintype.card ιR
          = finrank K (Submodule.span K (Set.range fun x : ιR => M.col (e x))) :=
            (finrank_span_eq_card hcols).symm
        _ ≤ finrank K (Submodule.span K (Set.range M.col)) := Submodule.finrank_mono hsub
    omega
  let Mi (i : Fin r) : Matrix ιR ιC K := Matrix.of fun ⟨c, k, g⟩ ⟨a, b, d⟩ =>
    alg.U i b a * alg.V i d c * alg.W i g k
  have hM_sum : M = ∑ i : Fin r, Mi i := by
    ext ⟨c, k, g⟩ ⟨a, b, d⟩
    simp only [M, Mi, Matrix.of_apply, Matrix.sum_apply]
    rw [alg.correct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht : ∀ {x y : ℕ} (N : Matrix (Fin y) (Fin x) K) (u : Fin x) (v : Fin y),
        (N * unitMatrix u v).trace = N v u := by
      intro x y N u v
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Matrix.of_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single u]; simp; (intro j _ hj; simp [hj]); simp
      · intro l _ hl; apply Finset.sum_eq_zero; intro j _; simp [hl]
      · simp
    rw [ht, ht, ht]
  have hMi_le : ∀ i : Fin r, (Mi i).rank ≤ (alg.V i).rank := by
    intro i
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row]
    let φ : (Fin q → K) →ₗ[K] (ιR → K) := {
      toFun := fun v ⟨c, k, g⟩ => alg.W i g k * v c
      map_add' := fun v₁ v₂ => by ext ⟨c, k, g⟩; simp [mul_add]
      map_smul' := fun t v => by ext ⟨c, k, g⟩; simp [smul_eq_mul]; ring
    }
    have hsub : Submodule.span K (Set.range (Mi i).col) ≤
        (Submodule.span K (Set.range (alg.V i).row)).map φ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨a, b, d⟩, rfl⟩
      refine ⟨alg.U i b a • (alg.V i).row d,
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩), ?_⟩
      ext ⟨c, k, g⟩
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        Matrix.row_apply, Matrix.col_apply, Mi, Matrix.of_apply]
      ring
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
  have hrank_add_two : ∀ (A B : Matrix ιR ιC K), (A + B).rank ≤ A.rank + B.rank := fun A B => by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
      Matrix.rank_eq_finrank_span_cols]
    have hsub : Submodule.span K (Set.range (A + B).col) ≤
        Submodule.span K (Set.range A.col) ⊔ Submodule.span K (Set.range B.col) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have : (A + B).col j = A.col j + B.col j := rfl
      rw [this]
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨j, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K (Set.range A.col)) (Submodule.span K (Set.range B.col))
    have hmono := Submodule.finrank_mono hsub
    omega
  have hrank_add : ∀ (S : Finset (Fin r)),
      (∑ i ∈ S, Mi i).rank ≤ ∑ i ∈ S, (Mi i).rank := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hrank_add_two (Mi a) (∑ i ∈ S, Mi i)).trans (Nat.add_le_add_left ih _)
  calc p * q * s = M.rank := hM_rank.symm
    _ = (∑ i : Fin r, Mi i).rank := by rw [hM_sum]
    _ ≤ ∑ i : Fin r, (Mi i).rank := hrank_add Finset.univ
    _ ≤ ∑ i : Fin r, (alg.V i).rank := Finset.sum_le_sum fun i _ => hMi_le i

/-! ## 4. Coordinatewise products, conductors, and the growth lemma (`lem:growth`) -/

/-- The subspace spanned by coordinatewise products `x * y` with `x ∈ X`, `y ∈ Y`. -/
def prodSub {n : ℕ} (X Y : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  Submodule.span K {z | ∃ x ∈ X, ∃ y ∈ Y, z = x * y}

/-- Coordinatewise conductor `(L : X) = {z | ∀ x ∈ X, x * z ∈ L}`. -/
def condSub {n : ℕ} (L X : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {z | ∀ x ∈ X, x * z ∈ L}
  add_mem' {z₁ z₂} h₁ h₂ x hx := by rw [mul_add]; exact L.add_mem (h₁ x hx) (h₂ x hx)
  zero_mem' x _ := by rw [mul_zero]; exact L.zero_mem
  smul_mem' c _z h x hx := by
    have : x * (c • _z) = c • (x * _z) := by ext i; simp [mul_left_comm]
    rw [this]; exact L.smul_mem c (h x hx)

theorem mul_mem_prodSub {n : ℕ} {X Y : Submodule K (Fin n → K)}
    {x y : Fin n → K} (hx : x ∈ X) (hy : y ∈ Y) : x * y ∈ prodSub X Y :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem prodSub_le_iff {n : ℕ} {X Y Z : Submodule K (Fin n → K)} :
    prodSub X Y ≤ Z ↔ ∀ x ∈ X, ∀ y ∈ Y, x * y ∈ Z := by
  constructor
  · intro h x hx y hy; exact h (mul_mem_prodSub hx hy)
  · intro h; exact Submodule.span_le.mpr fun _ ⟨x, hx, y, hy, hz⟩ => hz ▸ h x hx y hy

theorem prodSub_mono {n : ℕ} {X X' Y Y' : Submodule K (Fin n → K)}
    (hX : X ≤ X') (hY : Y ≤ Y') : prodSub X Y ≤ prodSub X' Y' :=
  prodSub_le_iff.mpr fun _ hx _ hy => mul_mem_prodSub (hX hx) (hY hy)

theorem le_prodSub_of_one_mem {n : ℕ} {X Y : Submodule K (Fin n → K)}
    (h1 : (1 : Fin n → K) ∈ X) : Y ≤ prodSub X Y := fun y hy => by
  simpa using mul_mem_prodSub h1 hy

theorem prodSub_condSub_le {n : ℕ} (L X : Submodule K (Fin n → K)) :
    prodSub X (condSub L X) ≤ L :=
  prodSub_le_iff.mpr fun x hx z hz => hz x hx

/-- `lem:growth`: if `X, Y ≠ ⊥` have no nonzero zero pairs `x * y = 0`, then
`finrank X + finrank Y ≤ finrank (prodSub X Y) + 1`. -/
theorem growth_lemma {n : ℕ} (X Y : Submodule K (Fin n → K))
    (hX : X ≠ ⊥) (hY : Y ≠ ⊥)
    (hnz : ∀ x ∈ X, ∀ y ∈ Y, x * y = 0 → x = 0 ∨ y = 0) :
    finrank K X + finrank K Y ≤ finrank K (prodSub X Y) + 1 := by
  suffices h : ∀ d : ℕ, ∀ X : Submodule K (Fin n → K),
      finrank K X = d → d ≠ 0 →
      (∀ x ∈ X, ∀ y ∈ Y, x * y = 0 → x = 0 ∨ y = 0) →
      d + finrank K Y ≤ finrank K (prodSub X Y) + 1 by
    exact h (finrank K X) X rfl (by
      intro h0
      exact hX (Submodule.finrank_eq_zero.mp h0)) hnz
  intro d
  induction d with
  | zero => intro _ _ h0; exact absurd rfl h0
  | succ d ih =>
    intro X hd _ hnzX
    rcases eq_or_ne d 0 with rfl | hd0
    · obtain ⟨x₀, hx₀, hx₀0⟩ : ∃ x ∈ X, x ≠ 0 := by
        by_contra hall; push Not at hall
        have : X = ⊥ := (Submodule.eq_bot_iff X).mpr hall
        rw [this, finrank_bot] at hd; omega
      let φ : Y →ₗ[K] prodSub X Y := {
        toFun := fun y => ⟨x₀ * y.val, mul_mem_prodSub hx₀ y.property⟩
        map_add' := fun y₁ y₂ => Subtype.ext (mul_add _ _ _)
        map_smul' := fun c y => Subtype.ext (by ext i; simp [mul_left_comm])
      }
      have hinj : Function.Injective φ := by
        intro y₁ y₂ hy
        have heq : x₀ * (y₁.val - y₂.val) = 0 := by
          rw [mul_sub, sub_eq_zero]; exact congrArg Subtype.val hy
        rcases hnzX x₀ hx₀ (y₁.val - y₂.val) (Y.sub_mem y₁.property y₂.property) heq with h | h
        · exact absurd h hx₀0
        · exact Subtype.ext (sub_eq_zero.mp h)
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    · -- Find a coordinate `i` where some `x ∈ X, y ∈ Y` satisfy `x i * y i ≠ 0`
      obtain ⟨x₀, hx₀, hx₀0⟩ : ∃ x ∈ X, x ≠ 0 := by
        by_contra hall; push Not at hall
        have : X = ⊥ := (Submodule.eq_bot_iff X).mpr hall
        rw [this, finrank_bot] at hd; omega
      obtain ⟨y₀, hy₀, hy₀0⟩ : ∃ y ∈ Y, y ≠ 0 := by
        by_contra hall; push Not at hall
        exact hY ((Submodule.eq_bot_iff Y).mpr hall)
      have hxy0 : x₀ * y₀ ≠ 0 := fun h =>
        (hnzX x₀ hx₀ y₀ hy₀ h).elim hx₀0 hy₀0
      obtain ⟨i, hi⟩ : ∃ i : Fin n, (x₀ * y₀) i ≠ 0 := Function.ne_iff.mp hxy0
      let ev : X →ₗ[K] K := {
        toFun := fun x => x.val i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      have hne : ev ⟨x₀, hx₀⟩ ≠ 0 := by
        intro h; apply hi; show x₀ i * y₀ i = 0; rw [show x₀ i = 0 from h, zero_mul]
      let X' : Submodule K (Fin n → K) := (LinearMap.ker ev).map X.subtype
      have hX'_le : X' ≤ X := by rintro _ ⟨x, _, rfl⟩; exact x.property
      have hrank_ev : finrank K (LinearMap.range ev) = 1 := by
        have htop : LinearMap.range ev = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by
            have h1 := Submodule.finrank_le (LinearMap.range ev)
            have h2 : 0 < finrank K (LinearMap.range ev) :=
              Module.finrank_pos_iff.mpr ⟨⟨⟨ev ⟨x₀, hx₀⟩, ⟨⟨x₀, hx₀⟩, rfl⟩⟩, 0,
                fun h => hne (congrArg Subtype.val h)⟩⟩
            rw [Module.finrank_self] at h1 ⊢; omega)
        rw [htop, finrank_top, Module.finrank_self]
      have hfin_X' : finrank K X' = d := by
        have hker : finrank K X' = finrank K (LinearMap.ker ev) :=
          (Submodule.equivMapOfInjective X.subtype X.subtype_injective (LinearMap.ker ev)).symm.finrank_eq
        have hnull := LinearMap.finrank_range_add_finrank_ker ev
        rw [hrank_ev, hd] at hnull; omega
      have hstep := ih X' hfin_X' hd0 fun x hx y hy hxy =>
        hnzX x (hX'_le hx) y hy hxy
      -- `prodSub X' Y` lies in `{z | z i = 0}`, which does not contain `x₀ * y₀`
      have hsub : prodSub X' Y < prodSub X Y := by
        refine lt_of_le_of_ne (prodSub_mono hX'_le le_rfl) ?_
        intro heq
        have hmem : x₀ * y₀ ∈ prodSub X' Y := heq ▸ mul_mem_prodSub hx₀ hy₀
        have hzero : ∀ z ∈ prodSub X' Y, z i = 0 := fun z hz => by
          refine Submodule.span_induction (p := fun z _ => z i = 0) ?_ rfl
            (fun a b _ _ ha hb => by simp [ha, hb])
            (fun c a _ ha => by simp [ha]) hz
          rintro _ ⟨x, ⟨⟨x', hx'⟩, hkerx, rfl⟩, y, _, rfl⟩
          have : x' i = 0 := hkerx
          simp [Pi.mul_apply, this]
        exact hi (hzero _ hmem)
      have hlt : finrank K (prodSub X' Y) < finrank K (prodSub X Y) :=
        Submodule.finrank_lt_finrank_of_lt hsub
      omega

end MM345
