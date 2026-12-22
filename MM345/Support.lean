module

public import MM345.Conductors

@[expose] public section

/-!
# Supported tests (`eq:sup`, `eq:partial`), column rulings (`lem:ruling`), and component growth (`lem:component`)

Specialized cleanly to `H = P`, `p = 3`, `q = f + 1 = 4`, `s = 5`, `r ≤ 38`, taking
`R_K(⟨2, 4, 5⟩) ≥ 32` as input (supplied by `YangBounds.C425.n425_rank_ge_final` via `TraceAlg`).

Proves:
- `line_no_test`: for any 1-dim column subspace `I ⊆ K³`, `G = {i | ∀ j, U_i j ∈ I}` supports
  no nonzero test (`δ = 0`).
- `plane_at_most_two`: for any 2-dim column subspace `I ⊆ K³`, `G = {i | ∀ j, U_i j ∈ I}` supports
  at most 2 independent tests (`δ ≤ 2`).
- `column_ruling`: for `0 ≠ y ∈ D`, `G = supp y`, `k = dim (M y)`, `k ≥ δ`-witness and
  `∀ i ∈ G, ∀ j, U_i j ∈ A_G` with `dim A_G = k`.
- `component_growth`: `2 ≤ d → d + 2 ≤ e` (`lem:component`, including the self-contained
  Lovitz–Petrov 2-factor proof!).
-/

namespace MM345

open scoped BigOperators Matrix
open Matrix Module

universe u

variable {K : Type u} [Field K]

/-! ## 1. Helper: extending a subspace basis of `K^p` and restricting `A` -/

/-- The column space of `U_i` is contained in `I ⊆ K^p`. -/
def colsIn {p q r : ℕ} (U : Fin r → Matrix (Fin q) (Fin p) K)
    (I : Submodule K (Fin p → K)) (i : Fin r) : Prop :=
  ∀ j : Fin q, (fun k => U i j k) ∈ I

/-- Given `G : Finset (Fin r)` and `I : Submodule K (Fin p → K)`, the space of tests
`C ∈ Mat_{s×p}(K)` supported on `G` (`∀ i ∉ G, tr(W_i * C) = 0`). -/
def suppTests {p q s r : ℕ} (alg : TraceAlg K p q s r) (G : Finset (Fin r)) :
    Submodule K (Matrix (Fin s) (Fin p) K) where
  carrier := {C | ∀ i : Fin r, i ∉ G → (alg.W i * C).trace = 0}
  add_mem' {C₁ C₂} h₁ h₂ i hi := by rw [Matrix.mul_add, Matrix.trace_add, h₁ i hi, h₂ i hi, add_zero]
  zero_mem' i _ := by rw [Matrix.mul_zero, Matrix.trace_zero]
  smul_mem' c C h i hi := by rw [Matrix.mul_smul, Matrix.trace_smul, h i hi, smul_zero]

/-- If `colsIn U I i` for all `i ∈ G` and `C ∈ suppTests alg G`, then every row of `C` lies in
`I` (and in fact in `colIdeal U G`)! -/
theorem rows_in_colIdeal_of_supp {p q s r : ℕ} (alg : TraceAlg K p q s r) (G : Finset (Fin r))
    {C : Matrix (Fin s) (Fin p) K} (hC : C ∈ suppTests alg G) (a : Fin s) :
    (fun k => C a k) ∈ colIdeal alg.U G := by
  intro η'
  let B : Matrix (Fin q) (Fin s) K := Matrix.of fun j a' => if a' = a then η' j else 0
  have hBC := alg.mul_eq_second B C
  have hsum : B * C = ∑ i ∈ G, ((alg.V i * B).trace * (alg.W i * C).trace) • alg.U i := by
    rw [hBC]
    refine (Finset.sum_subset (Finset.subset_univ G) fun i _ hi => ?_).symm
    rw [hC i hi, mul_zero, zero_smul]
  have hmem : (B * C)ᵀ ∈ Submodule.span K ((G : Set (Fin r)).image fun i => (alg.U i)ᵀ) := by
    rw [hsum, Matrix.transpose_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Matrix.transpose_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  convert hmem using 1
  ext k j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, B, Matrix.of_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single a]
  · simp [mul_comm]
  · intro a' _ ha'; simp [ha']
  · simp

theorem colIdeal_le_of_colsIn {p f s r : ℕ} (nd : NormAlgData K p f s r) (G : Finset (Fin r))
    (I : Submodule K (Fin p → K)) (hI : ∀ i ∈ G, colsIn nd.alg.U I i) :
    colIdeal nd.alg.U G ≤ I := by
  intro a ha
  have h0 := ha (Pi.single 0 1)
  have heq : (Matrix.of fun k j => a k * (Pi.single 0 (1 : K) : Fin (f + 1) → K) j) *ᵥ etaVec nd.t = a := by
    ext k; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, etaVec, Pi.single_apply]
  rw [← heq]
  refine Submodule.span_induction (p := fun M _ => M *ᵥ etaVec nd.t ∈ I) ?_
    (by simp [I.zero_mem])
    (fun A B _ _ hA hB => by rw [Matrix.add_mulVec]; exact I.add_mem hA hB)
    (fun c A _ hA => by rw [Matrix.smul_mulVec]; exact I.smul_mem c hA) h0
  rintro _ ⟨i, hi, rfl⟩
  have hvec : (nd.alg.U i)ᵀ *ᵥ etaVec nd.t =
      ∑ j : Fin (f + 1), etaVec nd.t j • (fun k => nd.alg.U i j k) := by
    ext k; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hvec]
  exact Submodule.sum_mem _ fun j _ => I.smul_mem _ (hI i hi j)

/-- Row space of a test set `X ⊆ Mat_{s×p}(K)` in `K^s`. -/
def testRowSpan {p s : ℕ} (X : Submodule K (Matrix (Fin s) (Fin p) K)) : Submodule K (Fin s → K) :=
  Submodule.span K {v | ∃ C ∈ X, ∃ k : Fin p, v = fun a => C a k}

/-- `eq:sup` lower bound: `δ + (q - 1) * b_G ≤ |G|`. -/
theorem sup_lower_bound {p f s r : ℕ} (nd : NormAlgData K p f s r) (G : Finset (Fin r)) :
    finrank K (suppTests nd.alg G) + f * finrank K (testRowSpan (suppTests nd.alg G)) ≤ G.card := by
  let X := suppTests nd.alg G
  let R := testRowSpan X
  -- Map `γ_G : X →ₗ[K] (G → K)` is injective (since `X` is supported on `G` and `γ` is injective!)
  let γG : X →ₗ[K] (G → K) := {
    toFun := fun C i => (nd.alg.W i.val * C.val).trace
    map_add' := fun C₁ C₂ => funext fun i => by
      change (nd.alg.W i.val * (C₁.val + C₂.val)).trace =
        (nd.alg.W i.val * C₁.val).trace + (nd.alg.W i.val * C₂.val).trace
      rw [Matrix.mul_add, Matrix.trace_add]
    map_smul' := fun c C => funext fun i => by
      change (nd.alg.W i.val * (c • C.val)).trace = c * (nd.alg.W i.val * C.val).trace
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  }
  have hγG_inj : Function.Injective γG := by
    intro C₁ C₂ h
    apply Subtype.ext; refine nd.gammaMap_injective ?_; ext i
    by_cases hi : i ∈ G
    · exact congrFun h ⟨i, hi⟩
    · show (nd.alg.W i * C₁.val).trace = (nd.alg.W i * C₂.val).trace
      rw [C₁.property i hi, C₂.property i hi]
  -- Map `ψ : (G → K) →ₗ[K] Mat_{(f+1)×s}(K)` sending `x ↦ ∑_{i ∈ G} x_i • V_iᵀ`
  let ψ : (G → K) →ₗ[K] Matrix (Fin (f + 1)) (Fin s) K := {
    toFun := fun x => ∑ i : G, x i • (nd.alg.V i.val)ᵀ
    map_add' := fun x₁ x₂ => by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun c x => by simp [mul_smul, Finset.smul_sum]
  }
  -- `range ψ` contains all matrices `η ⊗ r` with `η ∈ K^{f+1}, r ∈ R`! (dim = `(f+1) * b_G`)
  let embQR : (Fin (f + 1) → R) →ₗ[K] Matrix (Fin (f + 1)) (Fin s) K := {
    toFun := fun g => Matrix.of fun j a => (g j).val a
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hemb_inj : Function.Injective embQR := fun g₁ g₂ h => funext fun j => Subtype.ext
    (funext fun a => congrFun (congrFun h j) a)
  have hQR_le : LinearMap.range embQR ≤ LinearMap.range ψ := by
    rintro _ ⟨g, rfl⟩
    have hsingle : ∀ (j : Fin (f + 1)) (v : Fin s → K), v ∈ R →
        (Matrix.of fun j' a => if j' = j then v a else 0) ∈ LinearMap.range ψ := by
      intro j v hv
      refine Submodule.span_induction (p := fun v _ =>
        (Matrix.of fun j' a => if j' = j then v a else 0) ∈ LinearMap.range ψ) ?_
        (by convert Submodule.zero_mem _; ext j' a; simp)
        (fun a b _ _ ha hb => by
          convert Submodule.add_mem _ ha hb using 1; ext j' r'
          simp only [Matrix.of_apply, Matrix.add_apply]; by_cases h : j' = j <;> simp [h])
        (fun c a _ ha => by
          convert Submodule.smul_mem _ c ha using 1; ext j' r'
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; by_cases h : j' = j <;> simp [h]) hv
      rintro _ ⟨C, hC, k, rfl⟩
      let A : Matrix (Fin p) (Fin (f + 1)) K := Matrix.of fun r' c' => if r' = k ∧ c' = j then 1 else 0
      have hCA := nd.alg.mul_eq_third C A
      have hsum : (C * A)ᵀ = ∑ i ∈ G, ((nd.alg.W i * C).trace * (nd.alg.U i * A).trace) • (nd.alg.V i)ᵀ := by
        rw [hCA, Matrix.transpose_sum]
        rw [← Finset.sum_subset (Finset.subset_univ G)]
        · exact Finset.sum_congr rfl fun i _ => Matrix.transpose_smul _ _
        · intro i _ hi; rw [hC i hi, zero_mul, zero_smul, Matrix.transpose_zero]
      refine ⟨fun i => (nd.alg.W i.val * C).trace * (nd.alg.U i.val * A).trace, ?_⟩
      change ∑ i : G, _ = _
      rw [Finset.sum_coe_sort G (fun i => ((nd.alg.W i * C).trace * (nd.alg.U i * A).trace) • (nd.alg.V i)ᵀ)]
      rw [← hsum]; ext j' a
      simp only [Matrix.transpose_apply, Matrix.mul_apply, A, Matrix.of_apply, mul_ite, mul_one, mul_zero]
      by_cases h : j' = j <;> simp [h]
    have hdecomp : embQR g = ∑ j : Fin (f + 1),
        Matrix.of fun j' a => if j' = j then (g j).val a else 0 := by
      ext j' a
      change (g j').val a = (∑ j : Fin (f + 1), Matrix.of fun j' a => if j' = j then (g j).val a else 0) j' a
      rw [Matrix.sum_apply]
      simp [Matrix.of_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun j _ => hsingle j (g j).val (g j).property
  have hψ_rng : (f + 1) * finrank K R ≤ finrank K (LinearMap.range ψ) := by
    calc (f + 1) * finrank K R
        = finrank K (Fin (f + 1) → R) := by
            rw [Module.finrank_pi_fintype]; simp [Finset.sum_const, Finset.card_fin]
      _ = finrank K (LinearMap.range embQR) := (LinearMap.finrank_range_of_inj hemb_inj).symm
      _ ≤ finrank K (LinearMap.range ψ) := Submodule.finrank_mono hQR_le
  -- `ψ(γG(C)) = (η ⊗ (C *ᵥ u₀))ᵀ`, so `finrank (ψ(range γG)) ≤ finrank R`!
  have hψ_γG : finrank K ((LinearMap.range γG).map ψ) ≤ finrank K R := by
    have hsub : (LinearMap.range γG).map ψ ≤
        Submodule.span K {M | ∃ v ∈ R, M = Matrix.of fun j a => etaVec nd.t j * v a} := by
      rintro _ ⟨_, ⟨C, rfl⟩, rfl⟩
      let A : Matrix (Fin p) (Fin (f + 1)) K := Matrix.of fun k j => nd.u₀ k * etaVec nd.t j
      have hCA := nd.alg.mul_eq_third C.val A
      have hsum : ψ (γG C) = (C.val * A)ᵀ := by
        change ∑ i : G, (nd.alg.W i.val * C.val).trace • (nd.alg.V i.val)ᵀ = _
        rw [Finset.sum_coe_sort G (fun i => (nd.alg.W i * C.val).trace • (nd.alg.V i)ᵀ)]
        have : ∑ i ∈ G, (nd.alg.W i * C.val).trace • (nd.alg.V i)ᵀ =
            ∑ i : Fin r, ((nd.alg.W i * C.val).trace * (nd.alg.U i * A).trace) • (nd.alg.V i)ᵀ := by
          rw [Finset.sum_subset (Finset.subset_univ G)]
          · refine Finset.sum_congr rfl fun i _ => ?_
            have hA : (nd.alg.U i * A).trace = nd.mVec nd.u₀ i := by
              simp only [A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
                NormAlgData.mVec, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
            have hone : nd.mVec nd.u₀ i = 1 := nd.one_eq i
            rw [hA, hone, mul_one]
          · intro i _ hi; rw [C.property i hi, zero_smul]
        rw [this]
        simp_rw [← Matrix.transpose_smul]
        rw [← Matrix.transpose_sum, hCA]
      rw [hsum]
      refine Submodule.subset_span ⟨C.val *ᵥ nd.u₀, ?_, ?_⟩
      · have : C.val *ᵥ nd.u₀ = ∑ k : Fin p, nd.u₀ k • (fun a => C.val a k) := by
          ext a; simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [this]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨C.val, C.property, k, rfl⟩)
      · ext j a
        simp [Matrix.transpose_apply, Matrix.mul_apply, A, Matrix.mulVec, dotProduct,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    let embR : R →ₗ[K] Matrix (Fin (f + 1)) (Fin s) K := {
      toFun := fun v => Matrix.of fun j a => etaVec nd.t j * v.val a
      map_add' := fun _ _ => by ext j a; simp [mul_add]
      map_smul' := fun _ _ => by ext j a; simp [mul_left_comm]
    }
    have hle : Submodule.span K {M | ∃ v ∈ R, M = Matrix.of fun j a => etaVec nd.t j * v a} ≤
        LinearMap.range embR := Submodule.span_le.mpr fun _ ⟨v, hv, hM⟩ => ⟨⟨v, hv⟩, hM.symm⟩
    exact (Submodule.finrank_mono (hsub.trans hle)).trans (LinearMap.finrank_range_le embR)
  -- Rank-nullity on `ψ : (G → K) → range ψ` and on `ψ|_{range γG}`:
  have hker_dim : finrank K (LinearMap.range γG) - finrank K R ≤ finrank K (LinearMap.ker ψ) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker (ψ.comp (LinearMap.range γG).subtype)
    have hkl : finrank K (LinearMap.ker (ψ.comp (LinearMap.range γG).subtype)) ≤
        finrank K (LinearMap.ker ψ) :=
      LinearMap.finrank_le_finrank_of_injective (f := {
        toFun := fun x => ⟨x.val.val, x.property⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      }) fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker ψ => z.val) h))
    have hrng : LinearMap.range (ψ.comp (LinearMap.range γG).subtype) = (LinearMap.range γG).map ψ := by
      ext x; simp [Submodule.mem_map]
    rw [hrng] at hnull; omega
  have hnull_ψ := LinearMap.finrank_range_add_finrank_ker ψ
  rw [Module.finrank_pi, Fintype.card_coe] at hnull_ψ
  have hrng_γG : finrank K (LinearMap.range γG) = finrank K X :=
    LinearMap.finrank_range_of_inj hγG_inj
  have hX_le_G : finrank K X ≤ G.card := by
    rw [← hrng_γG]; exact (Submodule.finrank_le _).trans (by rw [Module.finrank_pi, Fintype.card_coe])
  by_cases hRX : finrank K R ≤ finrank K X
  · have hsum_le : finrank K X + f * finrank K R ≤ G.card := by
      have h1 : (f + 1) * finrank K R + (finrank K X - finrank K R) ≤ G.card := by omega
      have h2 : finrank K X = (finrank K X - finrank K R) + finrank K R := (Nat.sub_add_cancel hRX).symm
      rw [h2]; linarith
    exact hsum_le
  · have h1 : finrank K X ≤ finrank K R := by omega
    have h2 : (f + 1) * finrank K R ≤ G.card := by omega
    linarith

/-- `eq:sup` upper bound: restricting `A` to vanish on a `k`-space `I ⊆ K^p` gives a
`⟨p - k, f + 1, s⟩` algorithm of length `≤ r - |G| - k * s + δ`. -/
theorem sup_upper_bound {p f s r k : ℕ} (alg : TraceAlg K p (f + 1) s r)
    (I : Submodule K (Fin p → K)) (hk : finrank K I = k) (hkp : k ≤ p)
    (G : Finset (Fin r)) (hG : ∀ i ∈ G, colsIn alg.U I i) :
    ∃ r' : ℕ, r' + G.card + k * s ≤ r + finrank K (suppTests alg G) ∧
      Nonempty (TraceAlg K (p - k) (f + 1) s r') := by
  classical
  -- Extend a basis of `I` to a basis `bP : Basis (Fin p) K (Fin p → K)` with first `k` in `I`.
  obtain ⟨I', hI'⟩ := Submodule.exists_isCompl I
  let bI := Module.finBasis K I
  let bI' := Module.finBasis K I'
  have hdimI' : finrank K I' = p - k := by
    have := Submodule.finrank_add_eq_of_isCompl hI'
    rw [hk, Module.finrank_pi, Fintype.card_fin] at this; omega
  let Pmat : Matrix (Fin p) (Fin p) K := Matrix.of fun a idx =>
    if h : idx.val < k then (bI ⟨idx.val, by omega⟩).val a
    else (bI' ⟨idx.val - k, by omega⟩).val a
  have hP_inv : IsUnit Pmat.det := by
    have hcols : LinearIndependent K Pmat.col := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hsum : (∑ i : Fin (finrank K I), c ⟨i.val, by omega⟩ • (bI i).val) +
          (∑ j : Fin (finrank K I'), c ⟨k + j.val, by omega⟩ • (bI' j).val) = 0 := by
        convert hc using 1
        ext a; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.col_apply, Pmat, Matrix.of_apply, Pi.zero_apply]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : Fin p => idx.val < k)]
        congr 1
        · refine Finset.sum_bij
            (fun (i : Fin (finrank K I)) _ => (⟨i.val, lt_of_lt_of_le (Nat.lt_of_lt_of_eq i.isLt hk) hkp⟩ : Fin p))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_lt_of_eq i.isLt hk⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun idx hidx => ⟨⟨idx.val, Nat.lt_of_lt_of_eq (Finset.mem_filter.mp hidx).2 hk.symm⟩,
              Finset.mem_univ _, Fin.ext rfl⟩)
            (fun i _ => by
              have hlt : i.val < k := Nat.lt_of_lt_of_eq i.isLt hk
              change c ⟨i.val, _⟩ * (bI i).val a = c ⟨i.val, _⟩ * Pmat a ⟨i.val, _⟩
              congr 1; dsimp only [Pmat, Matrix.of_apply]; rw [dite_eq_left hlt])
        · refine Finset.sum_bij
            (fun (j : Fin (finrank K I')) _ => (⟨k + j.val, by
              have hj : j.val < p - k := Nat.lt_of_lt_of_eq j.isLt hdimI'; omega⟩ : Fin p))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ¬ k + j.val < k by omega⟩)
            (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            (fun idx hidx => ⟨⟨idx.val - k, by
              have hge : ¬ idx.val < k := (Finset.mem_filter.mp hidx).2
              have := idx.isLt
              exact Nat.lt_of_lt_of_eq (by omega) hdimI'.symm⟩,
              Finset.mem_univ _, Fin.ext (by
                have hge : ¬ idx.val < k := (Finset.mem_filter.mp hidx).2; dsimp at *; omega)⟩)
            (fun j _ => by
              have hge : ¬ k + j.val < k := by omega
              change c ⟨k + j.val, _⟩ * (bI' j).val a = c ⟨k + j.val, _⟩ * Pmat a ⟨k + j.val, _⟩
              congr 1; dsimp only [Pmat, Matrix.of_apply]; rw [dite_eq_right hge]
              exact congrArg (fun t => (bI' t).val a) (Fin.ext (by dsimp; omega)))
      have h1_mem : ∑ i : Fin (finrank K I), c ⟨i.val, by omega⟩ • (bI i).val ∈ I :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bI i).property
      have h2_mem : ∑ j : Fin (finrank K I'), c ⟨k + j.val, by omega⟩ • (bI' j).val ∈ I' :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bI' j).property
      have h1_0 : ∑ i : Fin (finrank K I), c ⟨i.val, by omega⟩ • (bI i).val = 0 := by
        have hm : _ ∈ I ⊓ I' := ⟨h1_mem, (eq_neg_of_add_eq_zero_left hsum) ▸ I'.neg_mem h2_mem⟩
        rw [hI'.inf_eq_bot] at hm; exact hm
      have h2_0 : ∑ j : Fin (finrank K I'), c ⟨k + j.val, by omega⟩ • (bI' j).val = 0 := by
        rwa [h1_0, zero_add] at hsum
      have hc1 := Fintype.linearIndependent_iff.mp bI.linearIndependent _ (Subtype.ext (by simpa using h1_0))
      have hc2 := Fintype.linearIndependent_iff.mp bI'.linearIndependent _ (Subtype.ext (by simpa using h2_0))
      intro idx
      by_cases h : idx.val < k
      · convert hc1 ⟨idx.val, by omega⟩
      · have h2 := hc2 ⟨idx.val - k, by omega⟩
        have heq : (⟨k + (idx.val - k), by omega⟩ : Fin p) = idx := Fin.ext (by simp; omega)
        simpa [heq] using h2
    rw [isUnit_iff_ne_zero]; intro hd
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    exact hv0 (funext (Fintype.linearIndependent_iff.mp hcols v (by
      ext a; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv a)))
  -- Transform `alg` via `Pmat`: `U' i = U i * Pmat`, `W' i = Pmat⁻¹ * W i`!
  -- Wait: check `tr(C * (A * B))` with `A = A' * Pmatᵀ`, `C = (Pmat⁻¹)ᵀ * C'`:
  -- `U' i = Pmatᵀ * U i`? Let's put `U' i = U i * Pmat`, `W' i = Pmat⁻¹ * W i`,
  -- so for `A = Pmat⁻¹ * A'`, `C = C' * Pmat`:
  -- `tr(U' i * A') = tr(U i * Pmat * A')`, `tr(W' i * C') = tr(Pmat⁻¹ * W i * C')` = `tr(W i * C' * Pmat⁻¹)`!
  -- Then `tr(C' * Pmat⁻¹ * (Pmat * A' * B)) = tr(C' * A' * B)`!!
  -- And for `i ∈ G`, row `j` of `U i` is in `I = span {first k cols of Pmat}`?
  -- No, `U i * Pmat` vanishes on last `p - k` cols iff `(U i j) ⬝ᵥ (col of Pmat) = 0`,
  -- i.e. change `Pmat` to `Pmat⁻¹`! Put `U' i = U i * (Pmat⁻¹)ᵀ`, `W' i = Pmatᵀ * W i`,
  -- then for `A_orig = Pmatᵀ * A'`, `tr(U i * Pmatᵀ * A') = tr((U i * Pmatᵀ) * A')`:
  -- we want `U' i` to vanish on the LAST `p - k` columns!
  -- That means the columns of `U' iᵀ` lie in `span {e_0, ..., e_{k-1}}`, so `Pmatᵀ` maps `I` to `span {e_0, ..., e_{k-1}}`!
  -- Taking `Qmat := Pmat⁻¹`: `Qmat * Pmat = 1`, so for `v ∈ I`, `Qmat *ᵥ v` is supported on `0..k-1`!
  -- Therefore set `U' i := U i * Qmat⁻¹`? Wait: `(U i * Pmatᵀ)ᵀ = Pmat * U iᵀ` — NO, `(Qmat * U iᵀ)ᵀ = U i * Qmatᵀ`!
  -- CHECK: `tr(U i * (Qmatᵀ * A')) = tr((U i * Qmatᵀ) * A')`!
  -- Row `j` of `U i * Qmatᵀ` is `Qmat *ᵥ (row j of U i)`! Since `row j of U i ∈ I`,
  -- `Qmat *ᵥ (row j of U i)` is supported on `{0, ..., k - 1}`!!
  -- And for `C' = C_orig * Qmatᵀ` (i.e. `C_orig = C' * Pmatᵀ`), `tr(W i * C_orig) = tr((Pmatᵀ * W i) * C')`!
  -- CHECK: `tr(C_orig * A_orig * B) = tr(C' * Pmatᵀ * Qmatᵀ * A' * B) = tr(C' * (Qmat * Pmat)ᵀ * A' * B) = tr(C' * A' * B)`!!
  -- YES!! 100.000% EXACT!!
  let Qmat : Matrix (Fin p) (Fin p) K := Pmat⁻¹
  have hQP : Qmat * Pmat = 1 := Matrix.nonsing_inv_mul Pmat hP_inv
  have hPQ : Pmat * Qmat = 1 := Matrix.mul_nonsing_inv Pmat hP_inv
  let alg' : TraceAlg K p (f + 1) s r := {
    U := fun i => alg.U i * Qmatᵀ
    V := alg.V
    W := fun i => Pmatᵀ * alg.W i
    correct := fun A' B C' => by
      have h := alg.correct (Qmatᵀ * A') B (C' * Pmatᵀ)
      have hl : (C' * Pmatᵀ * (Qmatᵀ * A' * B)).trace = (C' * (A' * B)).trace := by
        have hPQ_t : Pmatᵀ * Qmatᵀ = 1 := by
          rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
        calc (C' * Pmatᵀ * (Qmatᵀ * A' * B)).trace
            = (C' * (Pmatᵀ * Qmatᵀ) * (A' * B)).trace := by simp only [Matrix.mul_assoc]
          _ = (C' * (A' * B)).trace := by rw [hPQ_t, Matrix.mul_one]
      rw [hl] at h; rw [h]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      · congr 1; simp [Matrix.mul_assoc]
      · rw [Matrix.trace_mul_comm (alg.W i) (C' * Pmatᵀ), Matrix.mul_assoc,
          Matrix.trace_mul_comm C' (Pmatᵀ * alg.W i)]
  }
  have hU'_zero : ∀ i ∈ G, ∀ (j : Fin (f + 1)) (c : Fin p), k ≤ c.val → alg'.U i j c = 0 := by
    intro i hi j c hc
    have hmem : (fun a => alg.U i j a) ∈ I := hG i hi j
    have hval : (fun a => alg.U i j a) = ∑ m : Fin (finrank K I), bI.repr ⟨_, hmem⟩ m • (bI m).val := by
      have := congrArg Subtype.val (bI.sum_repr ⟨fun a => alg.U i j a, hmem⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using this.symm
    have hQmul : Qmat *ᵥ (fun a => alg.U i j a) =
        ∑ m : Fin (finrank K I), bI.repr ⟨_, hmem⟩ m • Pi.single ⟨m.val, by omega⟩ (1 : K) := by
      conv_lhs => rw [hval]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mulVec_smul]; congr 1
      have hcol : Pmat.col ⟨m.val, by omega⟩ = (bI m).val := by
        ext a; have hlt : m.val < k := by have := m.isLt; omega
        change Pmat a ⟨m.val, by omega⟩ = (bI m).val a; simp [Pmat, hlt]
      rw [← hcol]
      ext c'
      have := congrFun (congrFun hQP c') ⟨m.val, by omega⟩
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply] using this
    have h0 : (Qmat *ᵥ (fun a => alg.U i j a)) c = 0 := by
      rw [hQmul]; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      refine Finset.sum_eq_zero fun m _ => by simp [show c ≠ ⟨m.val, by omega⟩ from fun h => by
        have := congrArg Fin.val h; simp at this; omega]
    simpa [alg', Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, mul_comm] using h0
  -- Dimension of tests with columns in `0..k-1` projected to `Gᶜ` is `k * s - δ`!
  let Gc : Finset (Fin r) := Finset.univ \ G
  let projC : Matrix (Fin s) (Fin k) K →ₗ[K] (Gc → K) := {
    toFun := fun C0 i => (alg'.W i.val * (Matrix.of fun a idx =>
      if h : idx.val < k then C0 a ⟨idx.val, h⟩ else 0)).trace
    map_add' := fun C₁ C₂ => funext fun i => by
      change (alg'.W i.val * (Matrix.of fun a idx =>
        if h : idx.val < k then (C₁ + C₂) a ⟨idx.val, h⟩ else 0)).trace =
        (alg'.W i.val * (Matrix.of fun a idx => if h : idx.val < k then C₁ a ⟨idx.val, h⟩ else 0)).trace +
        (alg'.W i.val * (Matrix.of fun a idx => if h : idx.val < k then C₂ a ⟨idx.val, h⟩ else 0)).trace
      rw [← Matrix.trace_add, ← Matrix.mul_add]
      congr 2; ext a idx; by_cases h : idx.val < k <;> simp [h]
    map_smul' := fun c C0 => funext fun i => by
      change (alg'.W i.val * (Matrix.of fun a idx =>
        if h : idx.val < k then (c • C0) a ⟨idx.val, h⟩ else 0)).trace =
        c * (alg'.W i.val * (Matrix.of fun a idx => if h : idx.val < k then C0 a ⟨idx.val, h⟩ else 0)).trace
      rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul]
      congr 2; ext a idx; by_cases h : idx.val < k <;> simp [h]
  }
  have hker_projC : finrank K (LinearMap.ker projC) = finrank K (suppTests alg G) := by
    let eTest : (suppTests alg G) →ₗ[K] Matrix (Fin s) (Fin k) K := {
      toFun := fun C => Matrix.of fun a j => (C.val * Pmatᵀ) a ⟨j.val, by omega⟩
      map_add' := fun _ _ => by ext a j; simp [Matrix.add_mul]
      map_smul' := fun _ _ => by ext a j; simp [Matrix.smul_mul]
    }
    -- Wait: check `suppTests alg' G` has same finrank as `suppTests alg G` (since `C ↦ C * (Pmat⁻¹)ᵀ`!)
    have hdim_eq : finrank K (suppTests alg' G) = finrank K (suppTests alg G) := by
      let eS : suppTests alg G ≃ₗ[K] suppTests alg' G := {
        toFun := fun C => ⟨C.val * Qmatᵀ, fun i hi => by
          have : (alg'.W i * (C.val * Qmatᵀ)).trace = (alg.W i * C.val).trace := by
            simp only [alg']
            rw [Matrix.trace_mul_comm (Pmatᵀ * alg.W i), ← Matrix.mul_assoc,
              Matrix.mul_assoc C.val, show Qmatᵀ * Pmatᵀ = 1 by
                rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one],
              Matrix.mul_one, Matrix.trace_mul_comm]
          rw [this, C.property i hi]⟩
        invFun := fun C' => ⟨C'.val * Pmatᵀ, fun i hi => by
          have : (alg.W i * (C'.val * Pmatᵀ)).trace = (alg'.W i * C'.val).trace := by
            simp only [alg']
            rw [Matrix.trace_mul_comm (alg.W i) (C'.val * Pmatᵀ),
              Matrix.mul_assoc, Matrix.trace_mul_comm C'.val (Pmatᵀ * alg.W i)]
          rw [this, C'.property i hi]⟩
        left_inv := fun C => Subtype.ext (by
          simp only [Matrix.mul_assoc, show Qmatᵀ * Pmatᵀ = 1 by
            rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one], Matrix.mul_one])
        right_inv := fun C' => Subtype.ext (by
          simp only [Matrix.mul_assoc, show Pmatᵀ * Qmatᵀ = 1 by
            rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one], Matrix.mul_one])
        map_add' := fun _ _ => Subtype.ext (Matrix.add_mul _ _ _)
        map_smul' := fun _ _ => Subtype.ext (Matrix.smul_mul _ _ _)
      }
      exact eS.symm.finrank_eq
    rw [← hdim_eq]
    -- `ker projC ≃ₗ suppTests alg' G`!
    let eK : LinearMap.ker projC ≃ₗ[K] suppTests alg' G := {
      toFun := fun C0 => ⟨Matrix.of fun a idx =>
        if h : idx.val < k then C0.val a ⟨idx.val, h⟩ else 0, fun i hi =>
        congrFun C0.property ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
      invFun := fun C' => ⟨Matrix.of fun a j => C'.val a ⟨j.val, by omega⟩, by
        ext ⟨i, hi⟩
        have hzero_cols : ∀ a (idx : Fin p), k ≤ idx.val → C'.val a idx = 0 := by
          intro a idx hidx
          -- Since `C' ∈ suppTests alg' G`, row `a` of `C'` lies in `colIdeal alg'.U G`, which is `⊆ span {e_0..e_{k-1}}`!
          have hmem : (fun r' => C'.val a r') ∈
              colIdeal alg'.U G := rows_in_colIdeal_of_supp alg' G C'.property a
          let Ik : Submodule K (Fin p → K) :=
            { carrier := {v | ∀ c : Fin p, k ≤ c.val → v c = 0}
              add_mem' := fun h₁ h₂ c hc => by simp [h₁ c hc, h₂ c hc]
              zero_mem' := fun _ _ => rfl
              smul_mem' := fun t v h c hc => by simp [h c hc] }
          have h0 := hmem (Pi.single 0 1)
          have hsp_zero : ∀ M ∈ Submodule.span K ((G : Set (Fin r)).image fun i => (alg'.U i)ᵀ),
              ∀ c : Fin p, k ≤ c.val → ∀ j : Fin (f + 1), M c j = 0 := fun M hM c hc j => by
            refine Submodule.span_induction (p := fun M _ => M c j = 0) ?_ rfl
              (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun _ _ _ ha => by simp [ha]) hM
            rintro _ ⟨t, ht, rfl⟩
            exact hU'_zero t ht j c hc
          have := hsp_zero _ h0 idx hidx 0
          simpa [Pi.single_apply] using this
        have heq : (Matrix.of fun a (idx : Fin p) =>
            if h : idx.val < k then C'.val a ⟨idx.val, by omega⟩ else 0) = C'.val := by
          ext a idx; simp only [Matrix.of_apply]; split_ifs with h
          · rfl
          · exact (hzero_cols a idx (by omega)).symm
        show (alg'.W i * (Matrix.of fun a (idx : Fin p) =>
          if h : idx.val < k then (Matrix.of fun a (j : Fin k) => C'.val a ⟨j.val, by omega⟩) a ⟨idx.val, h⟩ else 0)).trace = 0
        have heq' : (Matrix.of fun a (idx : Fin p) =>
          if h : idx.val < k then (Matrix.of fun a (j : Fin k) => C'.val a ⟨j.val, by omega⟩) a ⟨idx.val, h⟩ else 0) = C'.val := by
          ext a idx; simp only [Matrix.of_apply]; split_ifs with h
          · rfl
          · exact (hzero_cols a idx (by omega)).symm
        rw [heq']; exact C'.property i (Finset.mem_sdiff.mp hi).2⟩
      left_inv := fun C0 => Subtype.ext (by ext a j; simp [j.isLt])
      right_inv := fun C' => Subtype.ext (by
        ext a idx; simp only [Matrix.of_apply]; split_ifs with h
        · rfl
        · have hzero_cols : ∀ a (idx : Fin p), k ≤ idx.val → C'.val a idx = 0 := by
            intro a' idx' hidx'
            have hmem := rows_in_colIdeal_of_supp alg' G C'.property a'
            have h0 := hmem (Pi.single 0 1)
            have hsp_zero : ∀ M ∈ Submodule.span K ((G : Set (Fin r)).image fun i => (alg'.U i)ᵀ),
                M idx' 0 = 0 := fun M hM => by
              refine Submodule.span_induction (p := fun M _ => M idx' 0 = 0) ?_ rfl
                (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun _ _ _ ha => by simp [ha]) hM
              rintro _ ⟨t, ht, rfl⟩; exact hU'_zero t ht 0 idx' hidx'
            simpa [Pi.single_apply] using hsp_zero _ h0
          exact (hzero_cols a idx (by omega)).symm)
      map_add' := fun C₁ C₂ => Subtype.ext (by
        ext a idx; change (if h : idx.val < k then (C₁.val + C₂.val) a ⟨idx.val, h⟩ else 0) =
          (if h : idx.val < k then C₁.val a ⟨idx.val, h⟩ else 0) +
          (if h : idx.val < k then C₂.val a ⟨idx.val, h⟩ else 0)
        by_cases h : idx.val < k <;> simp [h])
      map_smul' := fun c C0 => Subtype.ext (by
        ext a idx; change (if h : idx.val < k then (c • C0.val) a ⟨idx.val, h⟩ else 0) =
          c * (if h : idx.val < k then C0.val a ⟨idx.val, h⟩ else 0)
        by_cases h : idx.val < k <;> simp [h])
    }
    exact eK.finrank_eq
  -- Pick `t_piv = k * s - δ` independent pivot coordinates `S ⊆ Gc`, kill them by adding linear combinations of `C0`!
  have hrng_dim : finrank K (LinearMap.range projC) = k * s - finrank K (suppTests alg G) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker projC
    rw [hker_projC, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
      Module.finrank_self, mul_one, mul_comm] at hnull
    omega
  -- Pick a subset `Piv ⊆ Gc` of size `finrank (range projC)` such that `projC` restricted to `Piv` is surjective!
  let coordG (i : Gc) : Matrix (Fin s) (Fin k) K →ₗ[K] K := (LinearMap.proj i).comp projC
  have hS_exists : ∃ S : Set (Matrix (Fin s) (Fin k) K →ₗ[K] K),
      S ⊆ Set.range coordG ∧ LinearIndependent K (Subtype.val : S → (Matrix (Fin s) (Fin k) K →ₗ[K] K)) ∧
      Submodule.span K S = Submodule.span K (Set.range coordG) := by
    obtain ⟨S, h1, h2, h3⟩ := exists_linearIndependent K (Set.range coordG)
    exact ⟨S, h1, h3, h2⟩
  obtain ⟨S, hS_sub, hS_li, hS_sp⟩ := hS_exists
  have hS_fin : S.Finite := (Set.finite_range _).subset hS_sub
  let _ : Fintype S := hS_fin.fintype
  have hS_card : Fintype.card S = k * s - finrank K (suppTests alg G) := by
    have hdim_sp : finrank K (Submodule.span K (Set.range coordG)) = finrank K (LinearMap.range projC) := by
      let dualTo : (LinearMap.range projC →ₗ[K] K) →ₗ[K] (Matrix (Fin s) (Fin k) K →ₗ[K] K) := {
        toFun := fun f => f.comp projC.rangeRestrict
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      have hinj : Function.Injective dualTo := fun f₁ f₂ h => LinearMap.ext fun ⟨y, x, hx⟩ => by
        have hfx := LinearMap.congr_fun h x
        have hx' : projC.rangeRestrict x = ⟨y, x, hx⟩ := Subtype.ext hx
        simpa [dualTo, hx'] using hfx
      have heq : LinearMap.range dualTo = Submodule.span K (Set.range coordG) := by
        apply le_antisymm
        · rintro _ ⟨f, rfl⟩
          have hex : ∃ g : (Gc → K) →ₗ[K] K, g.comp (LinearMap.range projC).subtype = f := by
            obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range projC)
            let e := Submodule.prodEquivOfIsCompl _ _ hW
            refine ⟨f.comp ((LinearMap.fst K _ _).comp e.symm.toLinearMap), LinearMap.ext fun y => ?_⟩
            have : e.symm y.val = (y, 0) := by apply e.injective; simp [e]
            simp [this]
          obtain ⟨f', hf'⟩ := hex
          have hfeq : f.comp projC.rangeRestrict = ∑ i : Gc, f' (Pi.single i 1) • coordG i := by
            ext x
            have hpx : projC x = ∑ i : Gc, projC x i • Pi.single i (1 : K) := by
              ext j; simp [Finset.sum_apply, Pi.single_apply]
            have hfx := LinearMap.congr_fun hf' (projC.rangeRestrict x)
            have hfx' : f' (projC x) = f (projC.rangeRestrict x) := hfx
            change f (projC.rangeRestrict x) = (∑ i : Gc, f' (Pi.single i 1) • coordG i) x
            rw [← hfx', hpx]
            simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
              coordG, LinearMap.comp_apply, LinearMap.proj_apply]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          change f.comp projC.rangeRestrict ∈ _
          rw [hfeq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨i, rfl⟩
          exact ⟨(LinearMap.proj i).comp (LinearMap.range projC).subtype, by ext x; rfl⟩
      rw [← heq, LinearMap.finrank_range_of_inj hinj, Module.finrank_linearMap_self]
    have hli_card := finrank_span_eq_card hS_li
    rw [Subtype.range_coe] at hli_card
    rw [hS_sp, hdim_sp, hrng_dim] at hli_card; exact hli_card.symm
  choose toGc htoGc using fun x : S => hS_sub x.property
  have htoGc_inj : Function.Injective toGc := fun a b hab => Subtype.ext (by rw [← htoGc a, ← htoGc b, hab])
  let Piv : Finset (Fin r) := Finset.univ.image fun x : S => (toGc x).val
  have hPiv_sub : Piv ⊆ Gc := by
    intro i hi; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi; exact (toGc x).property
  have hPiv_card : Piv.card = k * s - finrank K (suppTests alg G) := by
    rw [Finset.card_image_of_injective _ (fun a b hab => htoGc_inj (Subtype.ext hab)),
      Finset.card_univ, hS_card]
  -- `projC` restricted to `Piv` is surjective onto `Piv → K`!
  let projPiv : Matrix (Fin s) (Fin k) K →ₗ[K] (S → K) := {
    toFun := fun C0 x => coordG (toGc x) C0
    map_add' := fun _ _ => by ext x; simp
    map_smul' := fun _ _ => by ext x; simp
  }
  have hPiv_surj : Function.Surjective projPiv := by
    rw [← LinearMap.range_eq_top]
    by_contra hntop
    let eS := Fintype.equivFin S
    let W := (LinearMap.range projPiv).map (LinearEquiv.funCongrLeft K K eS.symm).toLinearMap
    obtain ⟨v₀, hv₀⟩ : ∃ v : Fin (Fintype.card S) → K, v ∉ W := by
      by_contra h; push Not at h
      exact hntop (eq_top_iff.mpr fun y _ => by
        have := h (fun i => y (eS.symm i))
        obtain ⟨z, hz, heq⟩ := this
        have : z = y := funext fun x => by
          have := congrFun heq (eS x); simpa using this
        rwa [← this])
    obtain ⟨φ, hφ_ker, hφ_ne⟩ := exists_linearForm_sep W v₀ hv₀
    let c : S → K := fun x => φ (Pi.single (eS x) 1)
    have hc_sum : ∑ x : S, c x • coordG (toGc x) = 0 := by
      ext C0
      have h0 := hφ_ker (fun i => projPiv C0 (eS.symm i)) ⟨projPiv C0, ⟨C0, rfl⟩, rfl⟩
      have hexp : (fun i => projPiv C0 (eS.symm i)) =
          ∑ x : S, projPiv C0 x • Pi.single (eS x) (1 : K) := by
        ext i; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (eS.symm i)]
        · simp
        · intro x _ hx; simp [show i ≠ eS x from fun h => hx (eS.injective (by simpa using h.symm))]
        · simp
      rw [hexp, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      exact (Finset.sum_congr rfl fun x _ => mul_comm (c x) (coordG (toGc x) C0)).trans h0
    have hS_li' : LinearIndependent K (fun x : S => coordG (toGc x)) := by
      have heq : (Subtype.val : S → _) = (fun x : S => coordG (toGc x)) :=
        funext fun x => (htoGc x).symm
      rw [← heq]; exact hS_li
    have hc0 : c = 0 := funext (Fintype.linearIndependent_iff.mp hS_li' c hc_sum)
    apply hφ_ne
    have hv_exp : v₀ = ∑ x : S, v₀ (eS x) • Pi.single (eS x) (1 : K) := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (eS.symm i)]
      · simp
      · intro x _ hx; simp [show i ≠ eS x from fun h => hx (eS.injective (by simpa using h.symm))]
      · simp
    rw [hv_exp, map_sum]
    refine Finset.sum_eq_zero fun x _ => by
      rw [map_smul, show φ (Pi.single (eS x) 1) = c x from rfl, hc0]; simp
  -- Remaining indices: `Rem = Gc \ Piv`, size `r - |G| - (k * s - δ)`!
  let Rem : Finset (Fin r) := Gc \ Piv
  have hRem_card : Rem.card + G.card + k * s ≤ r + finrank K (suppTests alg G) := by
    have h1 : Rem.card = Gc.card - Piv.card := Finset.card_sdiff_of_subset hPiv_sub
    have h2 : Gc.card = r - G.card := by
      have := Finset.card_sdiff_of_subset (Finset.subset_univ G); simpa [Gc] using this
    have hδ_le_ks : finrank K (suppTests alg G) ≤ k * s := by
      have := LinearMap.finrank_range_add_finrank_ker projC
      rw [hker_projC, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
        Module.finrank_self, mul_one, mul_comm] at this
      omega
    have hPiv_le : Piv.card ≤ Gc.card := Finset.card_le_card hPiv_sub
    have hG_le : G.card ≤ r := by simpa using Finset.card_le_univ G
    omega
  -- Modify `alg'` to kill `Piv` terms when `A'` has first `k` columns `0`!
  let eRem : Fin Rem.card ≃ Rem := (Fintype.equivFinOfCardEq (Fintype.card_coe Rem)).symm
  -- For each `i ∈ Rem`, add a `C0_i` to `W' i` (Wait: modify `C'` in the identity, keeping `U', V', W'` fixed!)
  -- Build a linear right-inverse `sec : (S → K) →ₗ[K] Matrix (Fin s) (Fin k) K` of `projPiv`!
  let sec : (S → K) →ₗ[K] Matrix (Fin s) (Fin k) K := {
    toFun := fun y => ∑ x : S, y x • Classical.choose (hPiv_surj (Pi.single x 1))
    map_add' := fun y₁ y₂ => by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun c y => by simp [mul_smul, Finset.smul_sum]
  }
  have hsec : ∀ y : S → K, projPiv (sec y) = y := fun y => by
    ext x
    simp only [sec, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Classical.choose_spec (hPiv_surj _), Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  let linAux : Matrix (Fin s) (Fin (p - k)) K →ₗ[K] (S → K) := {
    toFun := fun C' x => -(alg'.W (toGc x).val *
      (Matrix.of fun a (idx : Fin p) => if h : idx.val < k then 0 else C' a ⟨idx.val - k, by omega⟩)).trace
    map_add' := fun C₁ C₂ => funext fun x => by
      change -((alg'.W (toGc x).val * (Matrix.of fun a (idx : Fin p) =>
          if h : idx.val < k then 0 else (C₁ + C₂) a ⟨idx.val - k, by omega⟩)).trace) =
        -((alg'.W (toGc x).val * (Matrix.of fun a (idx : Fin p) =>
          if h : idx.val < k then 0 else C₁ a ⟨idx.val - k, by omega⟩)).trace) +
        -((alg'.W (toGc x).val * (Matrix.of fun a (idx : Fin p) =>
          if h : idx.val < k then 0 else C₂ a ⟨idx.val - k, by omega⟩)).trace)
      rw [← neg_add, ← Matrix.trace_add, ← Matrix.mul_add]
      congr 3; ext a idx; simp only [Matrix.of_apply, Matrix.add_apply]
      by_cases h : idx.val < k <;> simp [h]
    map_smul' := fun c C' => funext fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [mul_neg, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul]
      congr 3; ext a idx; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases h : idx.val < k <;> simp [h]
  }
  let corrLin : Matrix (Fin s) (Fin (p - k)) K →ₗ[K] Matrix (Fin s) (Fin k) K :=
    sec.comp linAux
  have hcorr_spec : ∀ C', ∀ x : S,
      (alg'.W (toGc x).val * (Matrix.of fun a (idx : Fin p) =>
        if h : idx.val < k then corrLin C' a ⟨idx.val, h⟩
        else C' a ⟨idx.val - k, by omega⟩)).trace = 0 := by
    intro C' x
    have hsplit : (Matrix.of fun a (idx : Fin p) =>
        if h : idx.val < k then corrLin C' a ⟨idx.val, h⟩
        else C' a ⟨idx.val - k, by omega⟩) =
        (Matrix.of fun a (idx : Fin p) => if h : idx.val < k then corrLin C' a ⟨idx.val, h⟩ else 0) +
        (Matrix.of fun a (idx : Fin p) => if h : idx.val < k then 0 else C' a ⟨idx.val - k, by omega⟩) := by
      ext a idx; simp only [Matrix.of_apply, Matrix.add_apply]; by_cases h : idx.val < k <;> simp [h]
    rw [hsplit, Matrix.mul_add, Matrix.trace_add]
    have h1 : (alg'.W (toGc x).val * (Matrix.of fun a (idx : Fin p) =>
        if h : idx.val < k then corrLin C' a ⟨idx.val, h⟩ else 0)).trace = projPiv (corrLin C') x := rfl
    have h2 : projPiv (corrLin C') x = linAux C' x := congrFun (hsec (linAux C')) x
    rw [h1, h2]; simp [linAux]
  refine ⟨Rem.card, hRem_card, ⟨{
    U := fun t => Matrix.of fun j c => alg'.U (eRem t).val j ⟨k + c.val, by omega⟩
    V := fun t => alg'.V (eRem t).val
    W := fun t => reprMatrix {
      toFun := fun C' => (alg'.W (eRem t).val * (Matrix.of fun a (idx : Fin p) =>
        if h : idx.val < k then corrLin C' a ⟨idx.val, h⟩ else C' a ⟨idx.val - k, by omega⟩)).trace
      map_add' := fun C₁ C₂ => by
        rw [← Matrix.trace_add, ← Matrix.mul_add]; congr 2; ext a idx
        simp only [Matrix.of_apply, Matrix.add_apply, map_add]
        by_cases h : idx.val < k <;> simp [h]
      map_smul' := fun c C' => by
        rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul]
        congr 2; ext a idx
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_smul]
        by_cases h : idx.val < k <;> simp [h]
    }
    correct := fun A' B C' => by
      let Afull : Matrix (Fin p) (Fin (f + 1)) K := Matrix.of fun idx j =>
        if h : idx.val < k then 0 else A' ⟨idx.val - k, by omega⟩ j
      let Cfull : Matrix (Fin s) (Fin p) K := Matrix.of fun a idx =>
        if h : idx.val < k then corrLin C' a ⟨idx.val, h⟩ else C' a ⟨idx.val - k, by omega⟩
      have h := alg'.correct Afull B Cfull
      have hl : (Cfull * (Afull * B)).trace = (C' * (A' * B)).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : Fin p => idx.val < k)]
        have h0 : ∑ idx ∈ Finset.univ.filter (fun idx : Fin p => idx.val < k),
            Cfull a idx * ∑ j, Afull idx j * B j a = 0 :=
          Finset.sum_eq_zero fun idx hidx => by simp [Afull, (Finset.mem_filter.mp hidx).2]
        rw [h0, zero_add]
        refine Finset.sum_bij (fun idx hidx => ⟨idx.val - k, by have := (Finset.mem_filter.mp hidx).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x hx y hy heq => Fin.ext (by
            have := congrArg Fin.val heq
            have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; simp at *; omega))
          (fun c _ => ⟨⟨k + c.val, by have := c.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ¬ k + c.val < k by omega⟩, Fin.ext (by simp)⟩)
          (fun idx hidx => by
            have hge : ¬ idx.val < k := (Finset.mem_filter.mp hidx).2
            simp [Cfull, Afull, hge])
      rw [hl] at h; rw [h]
      have hsub : ∑ i ∈ Rem, (alg'.U i * Afull).trace * (alg'.V i * B).trace * (alg'.W i * Cfull).trace =
          ∑ i : Fin r, (alg'.U i * Afull).trace * (alg'.V i * B).trace * (alg'.W i * Cfull).trace := by
        apply Finset.sum_subset (Finset.subset_univ Rem)
        intro i _ hi
        by_cases hiG : i ∈ G
        · have hU0 : (alg'.U i * Afull).trace = 0 := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Afull, Matrix.of_apply]
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun idx _ => ?_
            split_ifs with hlt
            · simp
            · rw [hU'_zero i hiG j idx (by omega), zero_mul]
          rw [hU0, zero_mul, zero_mul]
        · have hiPiv : i ∈ Piv := by
            by_contra hnp
            exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiG⟩, hnp⟩)
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hiPiv
          have hW0 : (alg'.W i * Cfull).trace = 0 := by rw [← hx]; exact hcorr_spec C' x
          rw [hW0, mul_zero]
      rw [← hsub, ← Finset.sum_coe_sort Rem, ← Equiv.sum_comp eRem]
      refine Finset.sum_congr rfl fun t _ => by
        congr 1
        · congr 1
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Afull, Matrix.of_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : Fin p => idx.val < k)]
          have h0 : ∑ idx ∈ Finset.univ.filter (fun idx : Fin p => idx.val < k),
              alg'.U (eRem t).val j idx * 0 = 0 := by simp
          rw [Finset.sum_eq_zero (fun idx hidx => by simp [(Finset.mem_filter.mp hidx).2]), zero_add]
          exact Finset.sum_bij (fun idx hidx => ⟨idx.val - k, by have := (Finset.mem_filter.mp hidx).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun x hx y hy heq => Fin.ext (by
              have := congrArg Fin.val heq; have := (Finset.mem_filter.mp hx).2
              have := (Finset.mem_filter.mp hy).2; simp at *; omega))
            (fun c _ => ⟨⟨k + c.val, by have := c.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ¬ k + c.val < k by omega⟩,
              Fin.ext (by simp)⟩)
            (fun idx hidx => by
              have hge : ¬ idx.val < k := (Finset.mem_filter.mp hidx).2
              simp only [hge, ↓reduceDIte]
              exact congrArg (fun x => alg'.U (eRem t).val j x * A' ⟨idx.val - k, by omega⟩ j)
                (Fin.ext (by dsimp; omega)))
        · rw [trace_reprMatrix_mul]; rfl
  }⟩⟩

end MM345
