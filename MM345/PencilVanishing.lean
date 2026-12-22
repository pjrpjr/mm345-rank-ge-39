module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Vanishing lemmas for linear matrix spaces over algebraically closed fields

Self-contained elementary proofs (zero Chow rings, zero Porteous, zero Eagon–Northcott,
zero characteristic restriction):

1. `exists_corank_of_succ_cols`: for any algebraically closed field `K`, any `s ≥ 1`, and any
   `s × (s + 1)` matrix `M` of homogeneous degree-1 polynomials in `K[x₀, x₁, x₂]`, there exists
   `u ≠ 0` in `K³` with `rank M(u) < s`.
   Proof: if `rank M(u) = s` for all `u ≠ 0`, the signed `s × s` minors `p₀, ..., p_s ∈ R_s`
   have no common projective zero, hence `gcd(p₀, ..., p_s) = 1` in the UFD `K[x₀, x₁, x₂]`,
   so `ker(M : R_t^{s+1} → R_{t+1}^s) = p · R_{t-s}`. Thus
   `dim coker(M) = s·C(t+3,2) - (s+1)·C(t+2,2) + C(t-s+2,2) = s(s+1)/2 > 0` for all `t ≥ s`.
   Yet by Nullstellensatz `x_i^N ∈ (p₀, ..., p_s)`, and Cramer's rule `M · adj_j(M) = ±p_j · I_s`
   makes `M : R_t^{s+1} → R_{t+1}^s` surjective for `t ≥ 3N + s`, contradiction!

2. Corollaries:
   - `surj_dim_ge_seven` (`s = 5`): `L ⊆ Hom(K³, K⁵)` surjective at every `u ≠ 0` ⇒ `7 ≤ finrank L`.
   - `inj_space_3_4_le_two` (`s = 3`): `T ⊆ Hom(K³, K⁴)` all nonzero injective ⇒ `finrank T ≤ 2`.
   - `inj_space_3_5_le_three` (`s = 4`, via `M(u)v = N(v)u`): `T ⊆ Hom(K³, K⁵)` all nonzero
     injective ⇒ `finrank T ≤ 3`.

3. `cubic_pencil_singular`: any 3 maps `J : Fin 3 → Hom(K², K³)` over `IsAlgClosed K` are linearly
   dependent at some `0 ≠ u ∈ K²`.
-/

namespace MM345

open scoped BigOperators Matrix
open MvPolynomial Matrix Module

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]

/-! ## 1. Elementary Hilbert dimension of homogeneous polynomials in 3 variables -/

private theorem fin3_sum_eq_deg (α : Fin 3 →₀ ℕ) : (α.sum fun _ e => e) = α.degree := rfl

private theorem fin3_deg_eq_sum (α : Fin 3 →₀ ℕ) : α.degree = ∑ i : Fin 3, α i := by
  rw [Finsupp.degree_apply]
  change ∑ i ∈ α.support, α i = ∑ i : Fin 3, α i
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
    simpa [Finsupp.mem_support_iff] using hj

private theorem fin3_deg_eq_add (α : Fin 3 →₀ ℕ) : α.degree = α 0 + α 1 + α 2 := by
  simpa [Fin.sum_univ_three, add_assoc] using fin3_deg_eq_sum α

private theorem fin3_weight_eq_deg (α : Fin 3 →₀ ℕ) : Finsupp.weight (1 : Fin 3 → ℕ) α = α.degree := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply]
  change (α.sum fun _ c => c • (1 : ℕ)) = α.sum fun _ c => c
  simp only [smul_eq_mul, mul_one]

private theorem fin3_hom_sum_eq {R : Type*} [CommSemiring R] {d : ℕ}
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous d)
    {α : Fin 3 →₀ ℕ} (hα : α ∈ f.support) : α.degree = d := by
  have h1 := hf (Finsupp.mem_support_iff.mp hα)
  rwa [fin3_weight_eq_deg] at h1

private theorem fin3_homComp_eq_zero_of_ne {R : Type*} [CommSemiring R] {n m : ℕ}
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous m) (hne : n ≠ m) :
    MvPolynomial.homogeneousComponent n f = 0 :=
  MvPolynomial.homogeneousComponent_eq_zero' n f fun α hα => by
    rw [← fin3_weight_eq_deg, hf (Finsupp.mem_support_iff.mp hα)]
    exact hne.symm

private theorem fin3_homComp_mul {R : Type*} [CommSemiring R] (n : ℕ)
    (f₁ f₂ : MvPolynomial (Fin 3) R) :
    MvPolynomial.homogeneousComponent n (f₁ * f₂) =
      ∑ x ∈ Finset.antidiagonal n,
        MvPolynomial.homogeneousComponent x.1 f₁ *
        MvPolynomial.homogeneousComponent x.2 f₂ := by
  ext α
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum, MvPolynomial.coeff_mul]
  split_ifs with hα
  · rw [show ∑ x ∈ Finset.antidiagonal n,
        (MvPolynomial.homogeneousComponent x.1 f₁ *
          MvPolynomial.homogeneousComponent x.2 f₂).coeff α =
      ∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal α,
        (if y.1.degree = x.1 then f₁.coeff y.1 else 0) *
        (if y.2.degree = x.2 then f₂.coeff y.2 else 0) from
      Finset.sum_congr rfl fun x _ => by
        rw [MvPolynomial.coeff_mul]
        exact Finset.sum_congr rfl fun y _ => by
          simp [MvPolynomial.coeff_homogeneousComponent]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨μ, ν⟩ hμν => ?_
    have hdeg : μ.degree + ν.degree = n := by
      have hm := Finset.mem_antidiagonal.mp hμν
      rw [← hα, ← hm, fin3_deg_eq_sum, fin3_deg_eq_sum, fin3_deg_eq_sum, ← Finset.sum_add_distrib]
      rfl
    rw [Finset.sum_eq_single (μ.degree, ν.degree)]
    · simp
    · intro ⟨a, b⟩ _ hne
      by_cases ha : μ.degree = a
      · have hb : ν.degree ≠ b := fun hb => hne (Prod.ext ha.symm hb.symm)
        simp [ha, hb]
      · simp [ha]
    · intro hn; exact absurd (Finset.mem_antidiagonal.mpr hdeg) hn
  · symm
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨μ, ν⟩ hμν => ?_
    simp only [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso; apply hα
      have hm := Finset.mem_antidiagonal.mp hμν
      have hadd : (μ + ν).degree = μ.degree + ν.degree := by
        rw [fin3_deg_eq_sum, fin3_deg_eq_sum, fin3_deg_eq_sum, ← Finset.sum_add_distrib]
        rfl
      rw [← hm, hadd, h1, h2, Finset.mem_antidiagonal.mp hab]
    · simp
    · simp
    · simp

private theorem fin3_homComp_totalDegree_ne_zero {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin 3) R} (hf : f ≠ 0) :
    MvPolynomial.homogeneousComponent f.totalDegree f ≠ 0 := by
  obtain ⟨α, hα, hdeg⟩ : ∃ α ∈ f.support, α.degree = f.totalDegree := by
    unfold MvPolynomial.totalDegree
    obtain ⟨α, hα, h⟩ := Finset.exists_mem_eq_sup f.support
      (MvPolynomial.support_nonempty.mpr hf) (fun s => s.sum fun _ e => e)
    exact ⟨α, hα, h.symm⟩
  intro h0
  have hc := congrArg (fun q => q.coeff α) h0
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  simp only [hdeg, ite_true] at hc
  exact Finsupp.mem_support_iff.mp hα hc

private theorem fin3_hom_dvd_isHom {s : ℕ} {p g q : MvPolynomial (Fin 3) K}
    (hp : p.IsHomogeneous s) (hp0 : p ≠ 0) (heq : p = g * q) :
    ∃ d, g.IsHomogeneous d ∧ d ≤ s := by
  have hg0 : g ≠ 0 := fun h0 => hp0 (by rw [heq, h0, zero_mul])
  have hq0 : q ≠ 0 := fun h0 => hp0 (by rw [heq, h0, mul_zero])
  have hcomp_eq : ∀ k, k ≠ s → MvPolynomial.homogeneousComponent k (g * q) = 0 := fun k hk => by
    rw [← heq]; exact fin3_homComp_eq_zero_of_ne hp hk
  have hsum_hi : MvPolynomial.homogeneousComponent (g.totalDegree + q.totalDegree) (g * q) =
      MvPolynomial.homogeneousComponent g.totalDegree g *
      MvPolynomial.homogeneousComponent q.totalDegree q := by
    rw [fin3_homComp_mul, Finset.sum_eq_single (g.totalDegree, q.totalDegree)]
    · intro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : g.totalDegree < a
      · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ ha, zero_mul]
      · have hb : q.totalDegree < b := by
          by_contra hle; exact hne (Prod.ext (by omega) (by omega))
        rw [MvPolynomial.homogeneousComponent_eq_zero _ _ hb, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
  have hhi_eq : g.totalDegree + q.totalDegree = s := by
    by_contra hne
    exact mul_ne_zero (fin3_homComp_totalDegree_ne_zero hg0) (fin3_homComp_totalDegree_ne_zero hq0)
      (hsum_hi ▸ hcomp_eq _ hne)
  let minDeg (f : MvPolynomial (Fin 3) K) (hf : f ≠ 0) : ℕ :=
    (f.support.image Finsupp.degree).min' ((MvPolynomial.support_nonempty.mpr hf).image _)
  have hmin_le : ∀ (f : MvPolynomial (Fin 3) K) (hf : f ≠ 0) {α : Fin 3 →₀ ℕ},
      α ∈ f.support → minDeg f hf ≤ α.degree :=
    fun f hf _ hα => Finset.min'_le _ _ (Finset.mem_image_of_mem _ hα)
  have hmin_ne : ∀ (f : MvPolynomial (Fin 3) K) (hf : f ≠ 0),
      MvPolynomial.homogeneousComponent (minDeg f hf) f ≠ 0 := by
    intro f hf
    obtain ⟨α, hα, hdeg⟩ := Finset.mem_image.mp (Finset.min'_mem
      (f.support.image Finsupp.degree) ((MvPolynomial.support_nonempty.mpr hf).image _))
    have hdeg' : α.degree = minDeg f hf := hdeg
    intro h0
    have hc := congrArg (fun r => r.coeff α) h0
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    simp only [hdeg', ite_true] at hc
    exact Finsupp.mem_support_iff.mp hα hc
  have hmin_zero : ∀ (f : MvPolynomial (Fin 3) K) (hf : f ≠ 0) {a : ℕ},
      a < minDeg f hf → MvPolynomial.homogeneousComponent a f = 0 := by
    intro f hf a ha; ext α
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hwa
    · by_contra hc
      have h1 := hmin_le f hf (Finsupp.mem_support_iff.mpr hc)
      omega
    · rfl
  have hsum_lo : MvPolynomial.homogeneousComponent (minDeg g hg0 + minDeg q hq0) (g * q) =
      MvPolynomial.homogeneousComponent (minDeg g hg0) g *
      MvPolynomial.homogeneousComponent (minDeg q hq0) q := by
    rw [fin3_homComp_mul, Finset.sum_eq_single (minDeg g hg0, minDeg q hq0)]
    · intro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : a < minDeg g hg0
      · rw [hmin_zero g hg0 ha, zero_mul]
      · have hb : b < minDeg q hq0 := by
          by_contra hle; exact hne (Prod.ext (by omega) (by omega))
        rw [hmin_zero q hq0 hb, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
  have hlo_eq : minDeg g hg0 + minDeg q hq0 = s := by
    by_contra hne
    exact mul_ne_zero (hmin_ne g hg0) (hmin_ne q hq0) (hsum_lo ▸ hcomp_eq _ hne)
  have hmin_le_tot : ∀ (f : MvPolynomial (Fin 3) K) (hf : f ≠ 0), minDeg f hf ≤ f.totalDegree := by
    intro f hf
    obtain ⟨α, hα, hdeg⟩ := Finset.mem_image.mp (Finset.min'_mem
      (f.support.image Finsupp.degree) ((MvPolynomial.support_nonempty.mpr hf).image _))
    have hdeg' : α.degree = minDeg f hf := hdeg
    exact hdeg'.symm.le.trans (MvPolynomial.le_totalDegree hα)
  have hg_eq : minDeg g hg0 = g.totalDegree := by
    have := hmin_le_tot g hg0; have := hmin_le_tot q hq0; omega
  refine ⟨g.totalDegree, fun α hα => ?_, by omega⟩
  have hne := Finsupp.mem_support_iff.mpr hα
  have h1 := hmin_le g hg0 hne
  have h2 : α.degree ≤ g.totalDegree := MvPolynomial.le_totalDegree hne
  rw [fin3_weight_eq_deg]; omega

/-- Exact dimension of homogeneous degree-`d` polynomials in `3` variables:
`(d + 2) * (d + 1) / 2`. -/
theorem finrank_homogeneous_fin3 (K : Type u) [Field K] (d : ℕ) :
    finrank K (MvPolynomial.homogeneousSubmodule (Fin 3) K d) = (d + 2) * (d + 1) / 2 := by
  let S := {α : Fin 3 →₀ ℕ | α.sum (fun _ e => e) = d}
  have hS : S.Finite := by
    have hsub : (⇑· : (Fin 3 →₀ ℕ) → (Fin 3 → ℕ)) '' S ⊆ Set.univ.pi (fun _ : Fin 3 => Set.Iic d) := by
      rintro _ ⟨α, hα, rfl⟩ i _
      show α i ≤ d
      have hle : α i ≤ ∑ j : Fin 3, α j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hsum : ∑ j : Fin 3, α j = d := by
        have : α.sum (fun _ e => e) = ∑ j ∈ α.support, α j := rfl
        rw [← hα, this]
        exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          simpa [Finsupp.mem_support_iff] using hj).symm
      omega
    have hfin := (Set.Finite.pi (fun _ : Fin 3 => Set.finite_Iic d)).subset hsub
    exact hfin.of_finite_image (fun a _ b _ h => by ext i; exact congrFun h i)
  let _ : Fintype S := hS.fintype
  -- Basis by monomials `X^α` with `deg α = d`
  let bFun : S → MvPolynomial.homogeneousSubmodule (Fin 3) K d := fun α =>
    ⟨MvPolynomial.monomial α.val (1 : K), by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_monomial (1 : K) α.property⟩
  have hli : LinearIndependent K bFun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc α
    have h := congrArg (fun p => p.val.coeff α.val) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, bFun, Submodule.coe_zero,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
      smul_eq_mul, mul_ite, mul_one, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    rw [Finset.sum_eq_single α] at h
    · simpa using h
    · intro β _ hβ
      have : β.val ≠ α.val := fun heq => hβ (Subtype.ext heq)
      simp [this]
    · simp
  have hsp : Submodule.span K (Set.range bFun) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨p, hp⟩ _
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    have hpeq : p = ∑ α ∈ p.support, p.coeff α • MvPolynomial.monomial α (1 : K) := by
      conv_lhs => rw [MvPolynomial.as_sum p]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hmem : (⟨p, hp⟩ : MvPolynomial.homogeneousSubmodule (Fin 3) K d) =
        ∑ α ∈ p.support.attach,
          p.coeff α.val • bFun ⟨α.val, by
            have hne : p.coeff α.val ≠ 0 := Finsupp.mem_support_iff.mp α.property
            have hw : (α.val.sum fun _ e => e) = d := by
              have h1 := hp hne
              simpa [Finsupp.weight_apply] using h1
            exact hw⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, bFun]
      rw [← Finset.sum_attach p.support
        (fun α => p.coeff α • MvPolynomial.monomial α (1 : K))] at hpeq
      exact hpeq
    rw [hmem]
    exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let b := Module.Basis.mk hli (by rw [hsp])
  rw [Module.finrank_eq_card_basis b]
  -- Count triples `(a, b, c) ∈ ℕ³` with `a + b + c = d`
  have hsum3 : ∀ α : Fin 3 →₀ ℕ, α.sum (fun _ e => e) = α 0 + α 1 + α 2 := fun α => by
    have : α.sum (fun _ e => e) = ∑ j : Fin 3, α j :=
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
        simpa [Finsupp.mem_support_iff] using hj
    simpa [Fin.sum_univ_three, add_assoc] using this
  let T := (Finset.range (d + 1)).sigma fun a => Finset.range (d + 1 - a)
  let e : S ≃ T := {
    toFun := fun α => ⟨Sigma.mk (α.val 0) (α.val 1), by
      have h : α.val.sum (fun _ e => e) = d := α.property
      rw [hsum3] at h
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_range.mpr (by dsimp only; omega)⟩⟩
    invFun := fun p =>
      ⟨Finsupp.equivFunOnFinite.symm ![p.val.1, p.val.2, d - p.val.1 - p.val.2], by
        have hmem := Finset.mem_sigma.mp p.property
        have ha : p.val.1 < d + 1 := Finset.mem_range.mp hmem.1
        have hb : p.val.2 < d + 1 - p.val.1 := Finset.mem_range.mp hmem.2
        show (Finsupp.equivFunOnFinite.symm ![p.val.1, p.val.2, d - p.val.1 - p.val.2]).sum (fun _ e => e) = d
        rw [hsum3]
        have h0 : (Finsupp.equivFunOnFinite.symm ![p.val.1, p.val.2, d - p.val.1 - p.val.2]) 0 = p.val.1 := rfl
        have h1 : (Finsupp.equivFunOnFinite.symm ![p.val.1, p.val.2, d - p.val.1 - p.val.2]) 1 = p.val.2 := rfl
        have h2 : (Finsupp.equivFunOnFinite.symm ![p.val.1, p.val.2, d - p.val.1 - p.val.2]) 2 = d - p.val.1 - p.val.2 := rfl
        rw [h0, h1, h2]; omega⟩
    left_inv := fun α => by
      have h := α.property; rw [Set.mem_setOf_eq, hsum3] at h
      apply Subtype.ext; ext j
      fin_cases j
      · rfl
      · rfl
      · change d - α.val 0 - α.val 1 = α.val 2; omega
    right_inv := fun p => by
      apply Subtype.ext; cases p with | mk s hs => cases s; rfl
  }
  rw [Fintype.card_congr e, Fintype.card_coe]
  show T.card = (d + 2) * (d + 1) / 2
  have hsum_eq : ∀ n : ℕ,
      ∑ a ∈ Finset.range (n + 1), (n + 1 - a) = (n + 2) * (n + 1) / 2 := fun n => by
    induction n with
    | zero => decide
    | succ n ihn =>
      have hstep : ∑ a ∈ Finset.range (n + 2), (n + 2 - a) =
          (n + 2) + ∑ a ∈ Finset.range (n + 1), (n + 1 - a) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero]
        rw [add_comm]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by omega
      rw [hstep, ihn]
      have h2 : 2 ∣ (n + 2) * (n + 1) := even_iff_two_dvd.mp (by
        simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (n + 2))
      have h3 : 2 ∣ (n + 3) * (n + 2) := even_iff_two_dvd.mp (by
        simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (n + 3))
      have hl : 2 * (n + 2 + (n + 2) * (n + 1) / 2) = (n + 3) * (n + 2) := by
        rw [mul_add, Nat.mul_div_cancel' h2]; ring
      have hr : 2 * ((n + 1 + 2) * (n + 1 + 1) / 2) = (n + 3) * (n + 2) := by
        change 2 * ((n + 3) * (n + 2) / 2) = (n + 3) * (n + 2)
        exact Nat.mul_div_cancel' h3
      omega
  have hT : ∀ n : ℕ,
      ((Finset.range (n + 1)).sigma fun a => Finset.range (n + 1 - a)).card =
        ∑ a ∈ Finset.range (n + 1), (n + 1 - a) := fun n => by
    rw [Finset.card_sigma]; simp
  exact (hT d).trans (hsum_eq d)

/-! ## 2. Homogeneous polynomials in 3 variables vanish at a nonzero point -/

/-- Every nonconstant homogeneous polynomial in `K[x₀, x₁, x₂]` over an algebraically closed
field `K` has a nonzero zero in `K³`. -/
theorem exists_nonzero_root_homogeneous (g : MvPolynomial (Fin 3) K) {d : ℕ} (hd : 0 < d)
    (hg : g.IsHomogeneous d) (hg0 : g ≠ 0) :
    ∃ u : Fin 3 → K, u ≠ 0 ∧ MvPolynomial.eval u g = 0 := by
  by_cases h100 : MvPolynomial.eval ![1, 0, 0] g = 0
  · exact ⟨![1, 0, 0], fun h => by have := congrFun h 0; simp at this, h100⟩
  by_cases h010 : MvPolynomial.eval ![0, 1, 0] g = 0
  · exact ⟨![0, 1, 0], fun h => by have := congrFun h 1; simp at this, h010⟩
  let P : Polynomial K :=
    MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C 1, Polynomial.C 0] g
  have hP_eval : ∀ t : K, P.eval t = MvPolynomial.eval ![t, 1, 0] g := by
    intro t
    change (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C 1, Polynomial.C 0] g).eval t = _
    have hcomp : (Polynomial.evalRingHom t).comp
        (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C 1, Polynomial.C 0]) =
        MvPolynomial.eval ![t, 1, 0] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; fin_cases i <;> simp
    exact RingHom.congr_fun hcomp g
  have hP_ne : P ≠ 0 := by
    intro h0
    have := hP_eval 0
    rw [h0, Polynomial.eval_zero] at this
    exact h010 this.symm
  have hP_coeff_d : P.coeff d = MvPolynomial.eval ![1, 0, 0] g := by
    have hdeg_f : ∀ α : Fin 3 →₀ ℕ, α.degree = α 0 + α 1 + α 2 := fun α => by
      have : α.degree = ∑ j : Fin 3, α j := by
        rw [Finsupp.degree_apply]
        exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          simpa [Finsupp.mem_support_iff] using hj
      simpa [Fin.sum_univ_three, add_assoc] using this
    have hev : MvPolynomial.eval ![1, 0, 0] g = g.coeff (Finsupp.single 0 d) := by
      rw [MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single (Finsupp.single 0 d)]
      · simp [Fin.prod_univ_three]
      · intro α hα hne
        have hsum : α 0 + α 1 + α 2 = d := by
          rw [← fin3_deg_eq_add]; exact fin3_hom_sum_eq hg hα
        have h12 : α 1 ≠ 0 ∨ α 2 ≠ 0 := by
          by_contra h; push Not at h
          apply hne; ext j; fin_cases j <;> simp <;> omega
        rcases h12 with h1 | h2
        · rw [Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 3)) (by simp [h1]), mul_zero]
        · rw [Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3)) (by simp [h2]), mul_zero]
      · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]
    rw [hev]
    show (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C 1, Polynomial.C 0] g).coeff d = _
    rw [MvPolynomial.eval₂_eq']
    have hcoeff_sum : ∀ (S : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → Polynomial K),
        (∑ x ∈ S, f x).coeff d = ∑ x ∈ S, (f x).coeff d :=
      fun S f => map_sum (Polynomial.lcoeff K d) f S
    rw [hcoeff_sum]
    rw [Finset.sum_eq_single (Finsupp.single 0 d)]
    · simp [Fin.prod_univ_three, Polynomial.coeff_X_pow_self]
    · intro α hα hne
      have hsum : α 0 + α 1 + α 2 = d := by
        rw [← fin3_deg_eq_add]; exact fin3_hom_sum_eq hg hα
      by_cases h2 : α 2 = 0
      · have h0lt : α 0 ≠ d := by
          intro h0eq; apply hne; ext j; fin_cases j <;> simp <;> omega
        simp [Fin.prod_univ_three, h2, Polynomial.coeff_C_mul_X_pow, Ne.symm h0lt]
      · rw [Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3)) (by simp [h2]), mul_zero,
          Polynomial.coeff_zero]
    · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]
  have hP_deg : P.natDegree ≠ 0 := by
    intro h0
    have : P.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact h100 (hP_coeff_d ▸ this)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P (by
    rw [Polynomial.degree_eq_natDegree hP_ne]
    exact_mod_cast hP_deg)
  exact ⟨![t, 1, 0], fun h => by have := congrFun h 1; simp at this, by rw [← hP_eval t]; exact ht⟩

/-! ## 3. Core theorem: `s × (s + 1)` linear matrix in `K[x₀, x₁, x₂]` always drops rank -/

/-- A degree-1 homogeneous polynomial in `K[x₀, x₁, x₂]` associated to a linear form
`ℓ : (Fin 3 → K) →ₗ[K] K`. -/
noncomputable def linMvPoly (ℓ : (Fin 3 → K) →ₗ[K] K) : MvPolynomial (Fin 3) K :=
  ∑ j : Fin 3, MvPolynomial.C (ℓ (Pi.single j 1)) * MvPolynomial.X j

theorem linMvPoly_isHomogeneous (ℓ : (Fin 3 → K) →ₗ[K] K) :
    (linMvPoly ℓ).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (ℓ (Pi.single j 1))).mul
      (MvPolynomial.isHomogeneous_X K j)

theorem eval_linMvPoly (ℓ : (Fin 3 → K) →ₗ[K] K) (u : Fin 3 → K) :
    MvPolynomial.eval u (linMvPoly ℓ) = ℓ u := by
  have hu : u = ∑ j : Fin 3, u j • Pi.single j (1 : K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hu]
  simp only [linMvPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Delete column `j` from an `s × (s + 1)` matrix, giving an `s × s` matrix. -/
def delCol {R : Type*} {s : ℕ} (M : Matrix (Fin s) (Fin (s + 1)) R) (j : Fin (s + 1)) :
    Matrix (Fin s) (Fin s) R :=
  M.submatrix id j.succAbove

/-- Signed `s × s` minors of an `s × (s + 1)` matrix. -/
def signedMinor {R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix (Fin s) (Fin (s + 1)) R) (j : Fin (s + 1)) : R :=
  (-1 : R) ^ j.val * (delCol M j).det

/-- `M *ᵥ (signedMinor M) = 0` (cofactor expansion of a matrix with a repeated row). -/
theorem mulVec_signedMinor {R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix (Fin s) (Fin (s + 1)) R) :
    M *ᵥ (signedMinor M) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, signedMinor]
  let N : Matrix (Fin (s + 1)) (Fin (s + 1)) R :=
    Matrix.of fun r c => Fin.cases (M i c) (fun r' => M r' c) r
  have hdet0 : N.det = 0 :=
    Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm (by
      ext c; simp [N])
  rw [Matrix.det_succ_row_zero] at hdet0
  have heq : ∑ j : Fin (s + 1), M i j * ((-1 : R) ^ j.val * (delCol M j).det) =
      ∑ j : Fin (s + 1), (-1 : R) ^ j.val * N 0 j * (N.submatrix Fin.succ j.succAbove).det := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : N.submatrix Fin.succ j.succAbove = delCol M j := by
      ext r c; simp [N, delCol]
    rw [hsub]; simp only [N, Matrix.of_apply, Fin.cases_zero]; ring
  rw [heq, hdet0]

/-- Drop index `j` from `r ≠ j` in `Fin (s + 1)` to get an index in `Fin s`. -/
def dropIdx {s : ℕ} (j r : Fin (s + 1)) (h : r ≠ j) : Fin s :=
  if hlt : r.val < j.val then ⟨r.val, by omega⟩
  else ⟨r.val - 1, by
    have hne : r.val ≠ j.val := fun he => h (Fin.ext he)
    omega⟩

theorem dropIdx_succAbove {s : ℕ} (j : Fin (s + 1)) (k : Fin s) :
    dropIdx j (j.succAbove k) (Fin.succAbove_ne j k) = k := by
  ext; unfold dropIdx Fin.succAbove
  by_cases h : k.castSucc < j
  · simp only [h, ite_true, Fin.val_castSucc]
    have hlt : k.val < j.val := h
    simp [hlt]
  · simp only [h, ite_false, Fin.val_succ]
    have hge : ¬ k.val + 1 < j.val := by
      have : j.val ≤ k.val := Nat.le_of_not_lt h; omega
    simp [hge]

/-- Cramer's rule: placing `adjugate (delCol M j)` into rows `≠ j` (and `0` in row `j`)
gives a right inverse up to `(-1)^j * signedMinor M j`. -/
theorem mul_padAdjugate {R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix (Fin s) (Fin (s + 1)) R) (j : Fin (s + 1)) :
    M * (Matrix.of fun (r : Fin (s + 1)) (c : Fin s) =>
      if h : r = j then 0 else (delCol M j).adjugate (dropIdx j r h) c) =
    (delCol M j).det • (1 : Matrix (Fin s) (Fin s) R) := by
  have hkey : ∀ (i c : Fin s),
      ∑ r : Fin (s + 1), M i r *
        (if h : r = j then 0 else (delCol M j).adjugate (dropIdx j r h) c) =
      ∑ k : Fin s, (delCol M j) i k * (delCol M j).adjugate k c := by
    intro i c
    rw [Fin.sum_univ_succAbove _ j]
    simp only [dite_true, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dif_neg (Fin.succAbove_ne j k), delCol, Matrix.submatrix_apply, id_eq,
      dropIdx_succAbove]
  ext i c
  rw [Matrix.mul_apply]
  have h := hkey i c
  simp only [Matrix.of_apply] at *
  have hdet_eq := congrFun (congrFun (Matrix.mul_adjugate (delCol M j)) i) c
  rw [← hdet_eq, Matrix.mul_apply, ← h]

/-- The signed minors are homogeneous of degree `s`. -/
theorem signedMinor_isHomogeneous {R : Type*} [Field R] {s : ℕ}
    (M : Matrix (Fin s) (Fin (s + 1)) (MvPolynomial (Fin 3) R))
    (hM : ∀ i j, (M i j).IsHomogeneous 1) (j : Fin (s + 1)) :
    (signedMinor M j).IsHomogeneous s := by
  unfold signedMinor
  have hdet : (delCol M j).det.IsHomogeneous s := by
    rw [Matrix.det_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
    have hprod : (∏ i : Fin s, delCol M j (σ i) i).IsHomogeneous s := by
      have hgen : ∀ (S : Finset (Fin s)),
          (∏ i ∈ S, delCol M j (σ i) i).IsHomogeneous S.card := fun S => by
        classical
        induction S using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 3) R
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
          exact (hM (σ a) (j.succAbove a)).mul ih
      simpa using hgen Finset.univ
    have hc : ((Equiv.Perm.sign σ : ℤ) : R) = ((Equiv.Perm.sign σ : ℤ) : R) := rfl
    exact (MvPolynomial.isHomogeneous_C (Fin 3) ((Equiv.Perm.sign σ : ℤ) : R)).mul hprod
      |> fun h => by
        simpa [Units.smul_def, zsmul_eq_mul, MvPolynomial.C_eq_coe_nat] using h
  have : (-1 : MvPolynomial (Fin 3) R) ^ j.val = MvPolynomial.C ((-1 : R) ^ j.val) := by
    simp [map_pow, map_neg, map_one]
  rw [this]
  simpa using (MvPolynomial.isHomogeneous_C (Fin 3) ((-1 : R) ^ j.val)).mul hdet

/-- **Main vanishing theorem**: Over an algebraically closed field `K` (any characteristic),
every `s × (s + 1)` matrix `M` (`s ≥ 1`) of homogeneous degree-1 polynomials in `K[x₀, x₁, x₂]`
drops rank (`rank M(u) < s`) at some nonzero `u ∈ K³`. -/
theorem exists_corank_of_succ_cols {s : ℕ} (hs : 1 ≤ s)
    (M : Matrix (Fin s) (Fin (s + 1)) (MvPolynomial (Fin 3) K))
    (hM : ∀ i j, (M i j).IsHomogeneous 1) :
    ∃ u : Fin 3 → K, u ≠ 0 ∧ (M.map (MvPolynomial.eval u)).rank < s := by
  by_contra hno
  push_neg at hno
  let R := MvPolynomial (Fin 3) K
  let p : Fin (s + 1) → R := signedMinor M
  have hp_hom : ∀ j, (p j).IsHomogeneous s := signedMinor_isHomogeneous M hM
  have hp_eval : ∀ (u : Fin 3 → K) (j : Fin (s + 1)),
      MvPolynomial.eval u (p j) = signedMinor (M.map (MvPolynomial.eval u)) j := by
    intro u j
    simp only [p, signedMinor, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det, RingHom.mapMatrix_apply, delCol]
    rfl
  -- Step 1: `p(u) ≠ 0` for every `u ≠ 0`
  have hp_ne_zero_at : ∀ u : Fin 3 → K, u ≠ 0 → ∃ j, MvPolynomial.eval u (p j) ≠ 0 := by
    intro u hu
    have hrk : (M.map (MvPolynomial.eval u)).rank = s :=
      le_antisymm ((Matrix.rank_le_height _).trans (by simp)) (hno u hu)
    by_contra hall; push_neg at hall
    -- If all `s × s` minors vanish, `rank < s`!
    have hlt : (M.map (MvPolynomial.eval u)).rank < s := by
      have hdet0 : ∀ j : Fin (s + 1), (delCol (M.map (MvPolynomial.eval u)) j).det = 0 := by
        intro j
        have hj := hall j
        rw [hp_eval] at hj
        unfold signedMinor at hj
        have hsgn : (-1 : K) ^ j.val ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
        exact (mul_eq_zero.mp hj).resolve_left hsgn
      -- Take `s` columns spanning the column space: wait, `M` has `s + 1` columns and `s` rows,
      -- so if `rank = s`, there exist `s` linearly independent columns, i.e., omitting some `j`
      -- leaves an invertible `s × s` submatrix!
      by_contra hge
      rw [not_lt] at hge
      have hli_exists : ∃ f : Fin s ↪ Fin (s + 1),
          LinearIndependent K (fun k => (M.map (MvPolynomial.eval u)).col (f k)) := by
        have hsp_rank : finrank K (Submodule.span K
            (Set.range (M.map (MvPolynomial.eval u)).col)) = s := by
          rw [← Matrix.rank_eq_finrank_span_cols]; omega
        obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent K
          (Set.range (M.map (MvPolynomial.eval u)).col)
        have ht_fin : t.Finite := (Set.finite_range _).subset ht_sub
        letI : Fintype t := ht_fin.fintype
        have ht_card : Fintype.card t = s := by
          have := finrank_span_eq_card ht_li
          rw [Subtype.range_coe, ht_span, hsp_rank] at this; exact this.symm
        choose g hg using fun x : t => ht_sub x.property
        have hginj : Function.Injective g := fun x y hxy => by
          ext1; rw [← hg x, ← hg y, hxy]
        let e : Fin s ≃ t := (Fintype.equivFinOfCardEq ht_card).symm
        refine ⟨⟨fun k => g (e k), hginj.comp e.injective⟩, ?_⟩
        have h1 : LinearIndependent K (Subtype.val ∘ e) := ht_li.comp e e.injective
        have heq : (Subtype.val ∘ e) = (fun k => (M.map (MvPolynomial.eval u)).col (g (e k))) :=
          funext fun k => (hg (e k)).symm
        exact heq ▸ h1
      obtain ⟨f, hf⟩ := hli_exists
      -- `f : Fin s ↪ Fin (s + 1)` misses exactly one index `j₀`
      have hmiss : ∃ j₀ : Fin (s + 1), j₀ ∉ Set.range f := by
        have hlt_card : (Finset.univ.image f).card < (Finset.univ : Finset (Fin (s + 1))).card := by
          rw [Finset.card_image_of_injective _ f.injective]; simp
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
        exact ⟨j₀, by simpa using hj₀⟩
      obtain ⟨j₀, hj₀⟩ := hmiss
      -- `range f = range j₀.succAbove`, so `delCol` has linearly independent columns, hence `det ≠ 0`!
      have hsub_li : LinearIndependent K (delCol (M.map (MvPolynomial.eval u)) j₀).col := by
        have hrange : ∀ k : Fin s, j₀.succAbove k ∈ Set.range f := by
          have hcard : (Finset.univ.image f).card = (Finset.univ.erase j₀).card := by
            rw [Finset.card_image_of_injective _ f.injective, Finset.card_erase_of_mem (Finset.mem_univ _)]
            simp
          have heq : Finset.univ.image f = Finset.univ.erase j₀ :=
            Finset.eq_of_subset_of_card_le (fun x hx => by
              simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
              exact Finset.mem_erase.mpr ⟨fun heq => hj₀ (heq ▸ hx), Finset.mem_univ _⟩)
              hcard.ge
          intro k
          have hk : j₀.succAbove k ∈ Finset.univ.erase j₀ :=
            Finset.mem_erase.mpr ⟨Fin.succAbove_ne j₀ k, Finset.mem_univ _⟩
          rw [← heq] at hk
          simpa using hk
        choose σ hσ using hrange
        have hσ_inj : Function.Injective σ := fun a b hab =>
          Fin.succAbove_right_injective (by rw [← hσ a, ← hσ b, hab])
        have h1 : LinearIndependent K (fun k : Fin s => (M.map (MvPolynomial.eval u)).col (f (σ k))) :=
          hf.comp σ hσ_inj
        have heq : (fun k : Fin s => (M.map (MvPolynomial.eval u)).col (f (σ k))) =
            (delCol (M.map (MvPolynomial.eval u)) j₀).col :=
          funext fun k => funext fun i => by
            show M.map (MvPolynomial.eval u) i (f (σ k)) = delCol (M.map (MvPolynomial.eval u)) j₀ i k
            simp [delCol, hσ k]
        rwa [← heq]
      have hdet_ne : (delCol (M.map (MvPolynomial.eval u)) j₀).det ≠ 0 := by
        intro hd
        obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
        rw [Fintype.linearIndependent_iff] at hsub_li
        exact hv0 (funext (hsub_li v (by
          ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv i)))
      exact hdet_ne (hdet0 j₀)
    omega
  -- Step 2: `p` has no nonconstant common factor in `R`
  have hgcd : ∀ g : R, (∀ j, g ∣ p j) → IsUnit g := by
    intro g hg
    by_contra hnu
    have hg0 : g ≠ 0 := by
      intro h0
      have := hp_ne_zero_at (Pi.single 0 1) (fun h => by have := congrFun h 0; simp at this)
      obtain ⟨j, hj⟩ := this
      obtain ⟨q, hq⟩ := hg j
      rw [h0, zero_mul] at hq
      exact hj (by rw [hq, map_zero])
    -- Pick a nonzero `p j₀`: since `g ∣ p j₀` and `p j₀` is homogeneous of degree `s`, `g` is homogeneous!
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, p j₀ ≠ 0 := by
      obtain ⟨j, hj⟩ := hp_ne_zero_at (Pi.single 0 1) (fun h => by have := congrFun h 0; simp at this)
      exact ⟨j, fun h0 => hj (by rw [h0, map_zero])⟩
    obtain ⟨q₀, hq₀⟩ := hg j₀
    have hg_hom : ∃ d, g.IsHomogeneous d :=
      let ⟨d, hd, _⟩ := fin3_hom_dvd_isHom (hp_hom j₀) hj₀ hq₀
      ⟨d, hd⟩
    have hdeg0_C : ∀ (f : R), f.IsHomogeneous 0 → ∃ c : K, f = MvPolynomial.C c := fun f hf => by
      refine ⟨f.coeff 0, ?_⟩
      ext α
      by_cases hα : α = 0
      · subst hα; simp [MvPolynomial.coeff_C]
      · simp only [MvPolynomial.coeff_C, if_neg (Ne.symm hα)]
        by_contra hne
        have h0 := hf hne
        have hsum0 : ∑ j : Fin 3, α j = 0 := by
          rw [← fin3_deg_eq_sum, ← fin3_weight_eq_deg, h0]
        have : ∀ i : Fin 3, α i = 0 := fun i => by
          have hle : α i ≤ ∑ j : Fin 3, α j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        exact hα (by ext i; exact this i)
    obtain ⟨dg, hghom⟩ := hg_hom
    have hdg_pos : 0 < dg := by
      by_contra h0
      have hdg0 : dg = 0 := by omega
      subst hdg0
      obtain ⟨c, rfl⟩ := hdeg0_C g hghom
      have hc0 : c ≠ 0 := by intro hc; exact hg0 (by simp [hc])
      exact hnu (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hc0))
    obtain ⟨u, hu0, hgu⟩ := exists_nonzero_root_homogeneous g hdg_pos hghom hg0
    obtain ⟨j, hj⟩ := hp_ne_zero_at u hu0
    obtain ⟨q, hq⟩ := hg j
    exact hj (by rw [hq, map_mul, hgu, zero_mul])
  -- Step 3: Nullstellensatz gives `N ≥ s` with `(X i)^N ∈ Ideal.span (Set.range p)`.
  let I : Ideal R := Ideal.span (Set.range p)
  have hzero : ∀ i : Fin 3, MvPolynomial.X i ∈ MvPolynomial.vanishingIdeal K
      (MvPolynomial.zeroLocus K I) := by
    intro i u hu
    by_cases h0 : u = 0
    · simp [h0]
    · exfalso
      obtain ⟨j, hj⟩ := hp_ne_zero_at u h0
      exact hj (hu (p j) (Ideal.subset_span ⟨j, rfl⟩))
  have hrad : ∀ i : Fin 3, ∃ N : ℕ, (MvPolynomial.X i : R) ^ N ∈ I := by
    intro i
    have hm := hzero i
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I] at hm
    exact hm
  choose Ni hNi using hrad
  let N : ℕ := max s (max (Ni 0) (max (Ni 1) (Ni 2)))
  have hXN : ∀ i : Fin 3, (MvPolynomial.X i : R) ^ N ∈ I := by
    intro i
    have hle : Ni i ≤ N := by fin_cases i <;> simp [N] <;> omega
    have : (MvPolynomial.X i : R) ^ N =
        (MvPolynomial.X i : R) ^ (N - Ni i) * (MvPolynomial.X i : R) ^ (Ni i) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; exact I.mul_mem_left _ (hNi i)
  -- Express `(X i)^N = ∑ j, c i j * p j` with `c i j` homogeneous of degree `N - s`!
  have hXN_rep : ∀ i : Fin 3, ∃ c : Fin (s + 1) → R,
      (∀ j, (c j).IsHomogeneous (N - s)) ∧ (MvPolynomial.X i : R) ^ N = ∑ j, c j * p j := by
    intro i
    have hm : (MvPolynomial.X i : R) ^ N ∈ I := hXN i
    rw [Ideal.mem_span_range_iff_exists_fun] at hm
    obtain ⟨c, hc⟩ := hm
    refine ⟨fun j => MvPolynomial.homogeneousComponent (N - s) (c j),
      fun j => MvPolynomial.homogeneousComponent_isHomogeneous (N - s) (c j), ?_⟩
    have h1 := congrArg (MvPolynomial.homogeneousComponent N) hc
    have hlhs : MvPolynomial.homogeneousComponent N ((MvPolynomial.X i : R) ^ N) =
        (MvPolynomial.X i : R) ^ N :=
      MvPolynomial.homogeneousComponent_eq_self (by simpa using (MvPolynomial.isHomogeneous_X K i).pow N)
    rw [← hlhs, ← h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fin3_homComp_mul]
    rw [Finset.sum_eq_single (N - s, s)]
    · rw [MvPolynomial.homogeneousComponent_eq_self (hp_hom j)]
    · intro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      have hb : b ≠ s := by intro h; apply hne; ext <;> omega
      rw [fin3_homComp_eq_zero_of_ne (hp_hom j) hb, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by have : s ≤ N := le_max_left _ _; omega)) h
  -- Step 4: Take `t = 3 * N + s` and consider `φ : (Fin (s+1) → R_t) →ₗ[K] (Fin s → R_{t+1})`.
  let t : ℕ := 3 * N + s
  let Hom (d : ℕ) := MvPolynomial.homogeneousSubmodule (Fin 3) K d
  let φ : (Fin (s + 1) → Hom t) →ₗ[K] (Fin s → Hom (t + 1)) := {
    toFun := fun q i => ⟨∑ j : Fin (s + 1), M i j * (q j).val, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
      have h := (hM i j).mul (q j).property
      simpa [add_comm] using h⟩
    map_add' := fun q₁ q₂ => by ext i; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c q => by ext i; simp [Finset.mul_sum, mul_left_comm]
  }
  -- Step 4a: `φ` is surjective (Cramer's rule + `(X i)^N ∈ I`)!
  have hsurj : Function.Surjective φ := by
    intro y
    -- It suffices to hit every monomial vector `Pi.single i₀ ⟨monomial α 1, _⟩`
    have hhit_mon : ∀ (i₀ : Fin s) (α : Fin 3 →₀ ℕ),
        (α.sum fun _ e => e) = t + 1 →
        ∃ q : Fin (s + 1) → Hom t,
          (∀ i, (φ q i).val = if i = i₀ then MvPolynomial.monomial α (1 : K) else 0) := by
      intro i₀ α hα
      have hsum3 : α 0 + α 1 + α 2 = t + 1 := by
        rw [← fin3_deg_eq_add]; exact hα
      have hbig : ∃ k : Fin 3, N ≤ α k := by
        by_contra hall; push_neg at hall
        have := hall 0; have := hall 1; have := hall 2; omega
      obtain ⟨k₀, hk₀⟩ := hbig
      obtain ⟨c, hc_hom, hc_eq⟩ := hXN_rep k₀
      let α' := α - Finsupp.single k₀ N
      have hα'_deg : (α'.sum fun _ e => e) = t + 1 - N := by
        have hadd : α' + Finsupp.single k₀ N = α := by
          ext k; simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h; subst h; omega; omega
        have hsum_add : (α' + Finsupp.single k₀ N).sum (fun _ e => e) =
            (α'.sum fun _ e => e) + ((Finsupp.single k₀ N).sum fun _ e => e) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        rw [hadd, hα, Finsupp.sum_single_index rfl] at hsum_add; omega
      have hmon_fac : MvPolynomial.monomial α (1 : K) =
          MvPolynomial.monomial α' (1 : K) * (MvPolynomial.X k₀ : R) ^ N := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        refine congrArg (fun β => MvPolynomial.monomial β (1 : K)) ?_
        ext k
        simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      -- Use Cramer's rule to hit `p j * g` for each `j`, with `g = monomial α' 1 * c j` of deg `t + 1 - s`!
      let qj (j : Fin (s + 1)) (r : Fin (s + 1)) : R :=
        ((-1 : R) ^ j.val) * (MvPolynomial.monomial α' (1 : K) * c j) *
          (if h : r = j then 0 else (delCol M j).adjugate (dropIdx j r h) i₀)
      have hadj_hom : ∀ (j : Fin (s + 1)) (r : Fin (s + 1)),
          (if h : r = j then (0 : R) else (delCol M j).adjugate (dropIdx j r h) i₀).IsHomogeneous (s - 1) := by
        intro j r
        by_cases hr : r = j
        · simp only [dif_pos hr]; exact MvPolynomial.isHomogeneous_zero _ _ _
        · simp only [dif_neg hr]; rw [Matrix.adjugate_apply, Matrix.det_apply]
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
          have hprod : (∏ x : Fin s,
              (delCol M j).updateRow i₀ (Pi.single (dropIdx j r hr) 1) (σ x) x).IsHomogeneous (s - 1) := by
            have := MvPolynomial.IsHomogeneous.prod Finset.univ
              (fun x : Fin s => (delCol M j).updateRow i₀ (Pi.single (dropIdx j r hr) 1) (σ x) x)
              (fun x => if σ x = i₀ then 0 else 1) (fun x _ => by
                by_cases hx : σ x = i₀
                · simp only [hx, ite_true, Matrix.updateRow_self, Pi.single_apply]
                  split_ifs
                  · exact MvPolynomial.isHomogeneous_one _ _
                  · exact MvPolynomial.isHomogeneous_zero _ _ _
                · simp only [hx, ite_false, Matrix.updateRow_ne hx]
                  exact hM (σ x) (j.succAbove x))
            have hsum_n : ∑ x : Fin s, (if σ x = i₀ then 0 else 1) = s - 1 := by
              have htot : ∑ x : Fin s, ((if σ x = i₀ then 0 else 1) +
                  (if σ x = i₀ then 1 else 0)) = s := by
                simp only [show ∀ b : Prop, ∀ [Decidable b],
                  (if b then 0 else 1) + (if b then 1 else 0) = 1 from fun b _ => by split_ifs <;> rfl,
                  Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
              have hone : ∑ x : Fin s, (if σ x = i₀ then 1 else 0) = 1 := by
                rw [Finset.sum_eq_single (σ.symm i₀)]
                · simp
                · intro x _ hx; simp [show σ x ≠ i₀ from fun h => hx (σ.injective (by simpa using h))]
                · simp
              rw [Finset.sum_add_distrib, hone] at htot; omega
            rw [hsum_n] at this; exact this
          simpa [Units.smul_def, zsmul_eq_mul, MvPolynomial.C_eq_coe_nat] using
            (MvPolynomial.isHomogeneous_C (Fin 3) ((Equiv.Perm.sign σ : ℤ) : K)).mul hprod
      refine ⟨fun r => ⟨∑ j : Fin (s + 1), qj j r, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
        have h1 : ((-1 : R) ^ j.val).IsHomogeneous 0 := by
          rw [show (-1 : R) ^ j.val = MvPolynomial.C ((-1 : K) ^ j.val) by simp [map_pow, map_neg, map_one]]
          exact MvPolynomial.isHomogeneous_C _ _
        have h2 := MvPolynomial.isHomogeneous_monomial (1 : K) hα'_deg
        have h3 := (h1.mul (h2.mul (hc_hom j))).mul (hadj_hom j r)
        have hd_eq : 0 + (t + 1 - N + (N - s)) + (s - 1) = t := by omega
        rwa [hd_eq] at h3⟩, ?_⟩
      intro i
      show ∑ r : Fin (s + 1), M i r * (∑ j : Fin (s + 1), qj j r) = _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin (s + 1),
          ∑ r : Fin (s + 1), M i r * qj j r =
          (if i = i₀ then MvPolynomial.monomial α' (1 : K) * (c j * p j) else 0) := by
        intro j
        have hmul := congrFun (congrFun (mul_padAdjugate M j) i) i₀
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero] at hmul
        calc ∑ r, M i r * qj j r
            = ((-1 : R) ^ j.val * (MvPolynomial.monomial α' (1 : K) * c j)) *
                ∑ r, M i r * (if h : r = j then 0 else (delCol M j).adjugate (dropIdx j r h) i₀) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by simp only [qj]; ring
          _ = ((-1 : R) ^ j.val * (MvPolynomial.monomial α' (1 : K) * c j)) *
                (if i = i₀ then (delCol M j).det else 0) := by rw [hmul]
          _ = if i = i₀ then MvPolynomial.monomial α' (1 : K) * (c j * p j) else 0 := by
              by_cases hi : i = i₀ <;> simp [hi, p, signedMinor] <;> ring
      simp_rw [hterm]
      split_ifs with hi
      · rw [← Finset.mul_sum, ← hc_eq, ← hmon_fac]
      · simp
    -- Build preimage of arbitrary `y` as sum over `i₀` and monomials in `(y i₀).val`
    choose pre hpre using hhit_mon
    have hhit_i0 : ∀ (i₀ : Fin s) (f : Hom (t + 1)),
        ∃ q : Fin (s + 1) → Hom t,
          (∀ i, (φ q i).val = if i = i₀ then f.val else 0) := by
      intro i₀ f
      have hmem : ∀ α ∈ f.val.support, (α.sum fun _ e => e) = t + 1 :=
        fun α hα => fin3_hom_sum_eq f.property hα
      refine ⟨∑ α ∈ f.val.support.attach,
          f.val.coeff α.val • pre i₀ α.val (hmem α.val α.property), ?_⟩
      intro i
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum,
        Submodule.coe_smul_of_tower, hpre, smul_ite, smul_zero]
      split_ifs with hi
      · rw [Finset.sum_attach f.val.support (fun α => f.val.coeff α • MvPolynomial.monomial α (1 : K))]
        conv_rhs => rw [MvPolynomial.as_sum f.val]
        refine Finset.sum_congr rfl fun α _ => by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      · simp
    choose preI hpreI using hhit_i0
    refine ⟨∑ i₀ : Fin s, preI i₀ (y i₀), ?_⟩
    ext i
    simp only [map_sum, Finset.sum_apply, Submodule.coe_sum, hpreI]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  -- Step 4b: `ker φ = {g • p | g ∈ Hom (t - s)}`, so `finrank (ker φ) = finrank (Hom (t - s))`!
  let ψ : Hom (t - s) →ₗ[K] (Fin (s + 1) → Hom t) := {
    toFun := fun g j => ⟨g.val * p j, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      have h := g.property.mul (hp_hom j)
      have hd : t - s + s = t := by omega
      rwa [hd] at h⟩
    map_add' := fun g₁ g₂ => by ext j; simp [add_mul]
    map_smul' := fun c g => by ext j; simp [mul_assoc]
  }
  have hp_ne : ∃ j₀, p j₀ ≠ 0 := by
    obtain ⟨j, hj⟩ := hp_ne_zero_at (Pi.single 0 1) (fun h => by have := congrFun h 0; simp at this)
    exact ⟨j, fun h0 => hj (by rw [h0, map_zero])⟩
  have hψ_inj : Function.Injective ψ := by
    intro g₁ g₂ h
    obtain ⟨j₀, hj₀⟩ := hp_ne
    have h0 := congrArg Subtype.val (congrFun h j₀)
    exact Subtype.ext (mul_right_cancel₀ hj₀ h0)
  have hker_ge : LinearMap.range ψ ≤ LinearMap.ker φ := by
    rintro _ ⟨g, rfl⟩
    refine funext fun i => Subtype.ext ?_
    change ∑ j, M i j * (g.val * p j) = 0
    have hmul : ∑ j, M i j * (g.val * p j) = g.val * (M *ᵥ p) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hmul, mulVec_signedMinor M, Pi.zero_apply, mul_zero]
  -- Step 4c: Hilbert dimension contradiction: `s * C(t+3,2) + C(t-s+2,2) ≤ (s+1) * C(t+2,2)`,
  -- yet `LHS = RHS + s(s+1)/2` with `s ≥ 1`!
  have : ∀ d : ℕ, Module.Finite K (Hom d) := fun d =>
    Module.finite_of_finrank_pos (by
      rw [show Hom d = MvPolynomial.homogeneousSubmodule (Fin 3) K d from rfl,
        finrank_homogeneous_fin3]
      have hd : 2 ≤ (d + 2) * (d + 1) := by nlinarith
      omega)
  have hker_ge_dim : finrank K (Hom (t - s)) ≤ finrank K (LinearMap.ker φ) := by
    calc finrank K (Hom (t - s))
        = finrank K (LinearMap.range ψ) := (LinearMap.finrank_range_of_inj hψ_inj).symm
      _ ≤ finrank K (LinearMap.ker φ) := Submodule.finrank_mono hker_ge
  have hnull := LinearMap.finrank_range_add_finrank_ker φ
  have hrng : finrank K (LinearMap.range φ) = s * finrank K (Hom (t + 1)) := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype]
    simp [Finset.sum_const]
  have hdom : finrank K (Fin (s + 1) → Hom t) = (s + 1) * finrank K (Hom t) := by
    rw [Module.finrank_pi_fintype]; simp [Finset.sum_const]
  rw [hrng, hdom] at hnull
  have hdim1 := finrank_homogeneous_fin3 K (t + 1)
  have hdim2 := finrank_homogeneous_fin3 K t
  have hdim3 := finrank_homogeneous_fin3 K (t - s)
  have hts : t - s = 3 * N := by omega
  have ht_eq : t = 3 * N + s := rfl
  have h2_d1 : 2 * finrank K (Hom (t + 1)) = (t + 3) * (t + 2) := by
    rw [show Hom (t + 1) = MvPolynomial.homogeneousSubmodule (Fin 3) K (t + 1) from rfl, hdim1]
    have hd : 2 ∣ (t + 3) * (t + 2) := even_iff_two_dvd.mp (by
      simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (t + 3))
    exact Nat.mul_div_cancel' hd
  have h2_d2 : 2 * finrank K (Hom t) = (t + 2) * (t + 1) := by
    rw [show Hom t = MvPolynomial.homogeneousSubmodule (Fin 3) K t from rfl, hdim2]
    have hd : 2 ∣ (t + 2) * (t + 1) := even_iff_two_dvd.mp (by
      simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (t + 2))
    exact Nat.mul_div_cancel' hd
  have h2_d3 : 2 * finrank K (Hom (t - s)) = (t - s + 2) * (t - s + 1) := by
    rw [show Hom (t - s) = MvPolynomial.homogeneousSubmodule (Fin 3) K (t - s) from rfl, hdim3]
    have hd : 2 ∣ (t - s + 2) * (t - s + 1) := even_iff_two_dvd.mp (by
      simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (t - s + 2))
    exact Nat.mul_div_cancel' hd
  have hle_nat : s * ((t + 3) * (t + 2)) + (t - s + 2) * (t - s + 1) ≤
      (s + 1) * ((t + 2) * (t + 1)) := by
    rw [← h2_d1, ← h2_d2, ← h2_d3]
    have : 2 * (s * finrank K (Hom (t + 1)) + finrank K (Hom (t - s))) ≤
        2 * ((s + 1) * finrank K (Hom t)) := by omega
    linarith
  rw [hts, ht_eq] at hle_nat
  have hid : s * ((3 * N + s + 3) * (3 * N + s + 2)) + (3 * N + 2) * (3 * N + 1) =
      (s + 1) * ((3 * N + s + 2) * (3 * N + s + 1)) + s * (s + 1) := by ring
  nlinarith

/-! ## 4. Three immediate corollaries + binary cubic singularity -/

/-- If `L ⊆ Hom(K³, K⁵)` satisfies `dim L(u) = 5` for all `0 ≠ u ∈ K³`, then `7 ≤ finrank L`. -/
theorem surj_dim_ge_seven (L : Submodule K ((Fin 3 → K) →ₗ[K] (Fin 5 → K)))
    (hsurj : ∀ u : Fin 3 → K, u ≠ 0 →
      finrank K (Submodule.map (LinearMap.applyₗ u) L) = 5) :
    7 ≤ finrank K L := by
  by_contra hlt
  have hle : finrank K L ≤ 6 := by omega
  have : Module.Free K L := Module.Free.of_divisionRing K L
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (finrank K L)) K L) := ⟨Module.finBasis K L⟩
  let J : Fin 6 → (Fin 3 → K) →ₗ[K] (Fin 5 → K) := fun j =>
    if h : j.val < finrank K L then (b ⟨j.val, h⟩).val else 0
  let M : Matrix (Fin 5) (Fin 6) (MvPolynomial (Fin 3) K) :=
    Matrix.of fun i j => linMvPoly ((LinearMap.proj i).comp (J j))
  obtain ⟨u, hu0, hrk⟩ := exists_corank_of_succ_cols (by decide : 1 ≤ 5) M
    (fun i j => linMvPoly_isHomogeneous _)
  have hsp : Submodule.map (LinearMap.applyₗ u) L ≤
      Submodule.span K (Set.range (M.map (MvPolynomial.eval u)).col) := by
    rintro _ ⟨f, hf, rfl⟩
    have hfeq : f = ∑ k, b.repr ⟨f, hf⟩ k • (b k).val := by
      have hsr := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
      rw [Submodule.coe_sum] at hsr
      exact hsr.symm
    rw [hfeq]
    simp only [map_sum, map_smul]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    have hlt_k : k.val < 6 := by omega
    refine Submodule.subset_span ⟨⟨k.val, hlt_k⟩, ?_⟩
    ext i
    simp [M, J, k.isLt, eval_linMvPoly]
  have h5 := hsurj u hu0
  have hle_r : 5 ≤ (M.map (MvPolynomial.eval u)).rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact h5.symm.le.trans (Submodule.finrank_mono hsp)
  omega

/-- Every linear subspace `T ⊆ Hom(K³, K⁴)` of injective maps (away from `0`) has `finrank T ≤ 2`. -/
theorem inj_space_3_4_le_two (T : Submodule K ((Fin 3 → K) →ₗ[K] (Fin 4 → K)))
    (hinj : ∀ C ∈ T, C ≠ 0 → Function.Injective C) :
    finrank K T ≤ 2 := by
  by_contra hgt
  let toArr : ((Fin 3 → K) →ₗ[K] (Fin 4 → K)) ≃ₗ[K] (Fin 3 × Fin 4 → K) := {
    toFun := fun g q => g (Pi.single q.1 1) q.2
    invFun := fun arr => {
      toFun := fun v j => ∑ i : Fin 3, v i * arr (i, j)
      map_add' := fun v₁ v₂ => funext fun j => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => funext fun j => by simp [Finset.mul_sum, mul_assoc]
    }
    left_inv := fun g => LinearMap.ext fun v => funext fun j => by
      have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : K) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
    right_inv := fun arr => funext fun ⟨i, j⟩ => by simp [Pi.single_apply]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  let Tarr : Submodule K (Fin 3 × Fin 4 → K) := T.map toArr.toLinearMap
  have hTarr_dim : finrank K Tarr = finrank K T :=
    ((Submodule.equivMapOfInjective toArr.toLinearMap toArr.injective T).finrank_eq).symm
  have hge : 3 ≤ finrank K Tarr := by omega
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (finrank K Tarr)) K Tarr) := ⟨Module.finBasis K Tarr⟩
  let C : Fin 3 → (Fin 3 → K) →ₗ[K] (Fin 4 → K) := fun k => toArr.symm (b ⟨k.val, by omega⟩).val
  have hC_mem : ∀ k : Fin 3, C k ∈ T := fun k => by
    obtain ⟨g, hg, hgeq⟩ := (b ⟨k.val, by omega⟩).property
    have : C k = g := by show toArr.symm (b ⟨k.val, by omega⟩).val = g; rw [← hgeq]; exact toArr.symm_apply_apply g
    rwa [this]
  let M : Matrix (Fin 3) (Fin 4) (MvPolynomial (Fin 3) K) :=
    Matrix.of fun i j => linMvPoly {
      toFun := fun a => ∑ k : Fin 3, a k * (b ⟨k.val, by omega⟩).val (i, j)
      map_add' := fun a₁ a₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.mul_sum, mul_assoc]
    }
  obtain ⟨a, ha0, hrk⟩ := exists_corank_of_succ_cols (by decide : 1 ≤ 3) M
    (fun i j => linMvPoly_isHomogeneous _)
  let f : (Fin 3 → K) →ₗ[K] (Fin 4 → K) := ∑ k : Fin 3, a k • C k
  have hf_mem : f ∈ T := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hC_mem k)
  have hf_ne : f ≠ 0 := by
    intro h0
    have hli : LinearIndependent K (fun k : Fin 3 => b ⟨k.val, by omega⟩) :=
      b.linearIndependent.comp (fun k : Fin 3 => ⟨k.val, by omega⟩)
        (fun x y h => Fin.ext (by simpa using congrArg Fin.val h))
    have hsum0 : ∑ k : Fin 3, a k • b ⟨k.val, by omega⟩ = 0 := by
      apply Subtype.ext; funext ⟨i, j⟩
      have hi := congrFun (LinearMap.congr_fun h0 (Pi.single i 1)) j
      simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, LinearMap.zero_apply, Pi.zero_apply, C] at hi
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
      simpa [toArr, Pi.single_apply] using hi
    exact ha0 (funext (Fintype.linearIndependent_iff.mp hli a hsum0))
  have hf_inj : Function.Injective f := hinj f hf_mem hf_ne
  have hcol_li : LinearIndependent K (fun i : Fin 3 => (M.map (MvPolynomial.eval a)).row i) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hf0 : f v = 0 := by
      ext j
      have hj := congrFun hv j
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Matrix.map_apply,
        M, Matrix.of_apply, eval_linMvPoly, LinearMap.coe_mk, AddHom.coe_mk,
        smul_eq_mul, Pi.zero_apply] at hj
      have hv_exp : v = ∑ i : Fin 3, v i • Pi.single i (1 : K) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv_exp]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f,
        LinearMap.sum_apply, LinearMap.smul_apply, C, toArr, LinearEquiv.coe_symm_mk]
      have : ∀ i : Fin 3, (∑ k : Fin 3, a k * ∑ i' : Fin 3, (Pi.single i (1 : K) : Fin 3 → K) i' * (b ⟨k.val, by omega⟩).val (i', j)) =
          ∑ k : Fin 3, a k * (b ⟨k.val, by omega⟩).val (i, j) := fun i =>
        Finset.sum_congr rfl fun k _ => by simp [Pi.single_apply]
      calc ∑ i : Fin 3, v i * ∑ k : Fin 3, a k * ∑ i' : Fin 3, (Pi.single i (1 : K) : Fin 3 → K) i' * (b ⟨k.val, by omega⟩).val (i', j)
          = ∑ i : Fin 3, v i * ∑ k : Fin 3, a k * (b ⟨k.val, by omega⟩).val (i, j) :=
            Finset.sum_congr rfl fun i _ => congrArg (v i * ·) (this i)
        _ = 0 := hj
    exact congrFun (hf_inj (hf0.trans (map_zero f).symm))
  have hge3 : 3 ≤ (M.map (MvPolynomial.eval a)).rank := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hcol_li]
    simp
  omega

/-- Every linear subspace `T ⊆ Hom(K³, K⁵)` of injective maps (away from `0`) has `finrank T ≤ 3`.
Uses the bilinear flip `M(a) v = N(v) a`, turning `5 × 3` in 4 vars into `4 × 5` in 3 vars! -/
theorem inj_space_3_5_le_three (T : Submodule K ((Fin 3 → K) →ₗ[K] (Fin 5 → K)))
    (hinj : ∀ C ∈ T, C ≠ 0 → Function.Injective C) :
    finrank K T ≤ 3 := by
  by_contra hgt
  let toArr : ((Fin 3 → K) →ₗ[K] (Fin 5 → K)) ≃ₗ[K] (Fin 3 × Fin 5 → K) := {
    toFun := fun g q => g (Pi.single q.1 1) q.2
    invFun := fun arr => {
      toFun := fun v j => ∑ i : Fin 3, v i * arr (i, j)
      map_add' := fun v₁ v₂ => funext fun j => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => funext fun j => by simp [Finset.mul_sum, mul_assoc]
    }
    left_inv := fun g => LinearMap.ext fun v => funext fun j => by
      have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : K) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
    right_inv := fun arr => funext fun ⟨i, j⟩ => by simp [Pi.single_apply]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  let Tarr : Submodule K (Fin 3 × Fin 5 → K) := T.map toArr.toLinearMap
  have hTarr_dim : finrank K Tarr = finrank K T :=
    ((Submodule.equivMapOfInjective toArr.toLinearMap toArr.injective T).finrank_eq).symm
  have hge : 4 ≤ finrank K Tarr := by omega
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (finrank K Tarr)) K Tarr) := ⟨Module.finBasis K Tarr⟩
  let C : Fin 4 → (Fin 3 → K) →ₗ[K] (Fin 5 → K) := fun k => toArr.symm (b ⟨k.val, by omega⟩).val
  have hC_mem : ∀ k : Fin 4, C k ∈ T := fun k => by
    obtain ⟨g, hg, hgeq⟩ := (b ⟨k.val, by omega⟩).property
    have : C k = g := by show toArr.symm (b ⟨k.val, by omega⟩).val = g; rw [← hgeq]; exact toArr.symm_apply_apply g
    rwa [this]
  let N : Matrix (Fin 4) (Fin 5) (MvPolynomial (Fin 3) K) :=
    Matrix.of fun k j => linMvPoly ((LinearMap.proj j).comp (C k))
  obtain ⟨v, hv0, hrk⟩ := exists_corank_of_succ_cols (by decide : 1 ≤ 4) N
    (fun k j => linMvPoly_isHomogeneous _)
  have hrow_dep : ¬ LinearIndependent K (N.map (MvPolynomial.eval v)).row := by
    intro hli
    have h := finrank_span_eq_card hli
    rw [← Matrix.rank_eq_finrank_span_row, Fintype.card_fin] at h
    omega
  rw [Fintype.linearIndependent_iff] at hrow_dep
  push Not at hrow_dep
  obtain ⟨a, ha_eq, k₀, hak₀⟩ := hrow_dep
  let f : (Fin 3 → K) →ₗ[K] (Fin 5 → K) := ∑ k : Fin 4, a k • C k
  have hf_mem : f ∈ T := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hC_mem k)
  have hf_ne : f ≠ 0 := by
    intro h0
    have hli : LinearIndependent K (fun k : Fin 4 => b ⟨k.val, by omega⟩) :=
      b.linearIndependent.comp (fun k : Fin 4 => ⟨k.val, by omega⟩)
        (fun x y h => Fin.ext (by simpa using congrArg Fin.val h))
    have hsum0 : ∑ k : Fin 4, a k • b ⟨k.val, by omega⟩ = 0 := by
      apply Subtype.ext; funext ⟨i, j⟩
      have hi := congrFun (LinearMap.congr_fun h0 (Pi.single i 1)) j
      simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, LinearMap.zero_apply, Pi.zero_apply, C] at hi
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
      simpa [toArr, Pi.single_apply] using hi
    exact hak₀ (Fintype.linearIndependent_iff.mp hli a hsum0 k₀)
  have hfv : f v = 0 := by
    ext j
    have hj := congrFun ha_eq j
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Matrix.map_apply,
      N, Matrix.of_apply, eval_linMvPoly, LinearMap.comp_apply, LinearMap.proj_apply,
      smul_eq_mul, Pi.zero_apply] at hj
    simpa [f, LinearMap.sum_apply, LinearMap.smul_apply] using hj
  exact hv0 (hinj f hf_mem hf_ne (by rw [hfv, map_zero]))

/-- A binary cubic pencil: any three linear maps `J : Fin 3 → Hom(K², K³)` over an algebraically
closed field `K` become linearly dependent at some nonzero `u ∈ K²`. -/
theorem cubic_pencil_singular (J : Fin 3 → (Fin 2 → K) →ₗ[K] (Fin 3 → K)) :
    ∃ u : Fin 2 → K, u ≠ 0 ∧ ¬ LinearIndependent K (fun m => J m u) := by
  let e0 : Fin 2 → K := Pi.single 0 1
  let e1 : Fin 2 → K := Pi.single 1 1
  let M : Matrix (Fin 3) (Fin 3) (Polynomial K) :=
    Matrix.of fun i m => Polynomial.C (J m e0 i) * Polynomial.X + Polynomial.C (J m e1 i)
  have hev : ∀ t : K, M.map (Polynomial.eval t) =
      Matrix.of fun i m => J m ![t, 1] i := by
    intro t; ext i m
    simp only [Matrix.map_apply, M, Matrix.of_apply, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    have hvec : (![t, 1] : Fin 2 → K) = t • e0 + e1 := by
      ext k; fin_cases k <;> simp [e0, e1]
    rw [hvec, map_add, map_smul]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  by_cases h0 : (M.map (Polynomial.eval 0)).det = 0
  · refine ⟨![0, 1], fun h => by have := congrFun h 1; simp at this, ?_⟩
    intro hli
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    rw [Fintype.linearIndependent_iff] at hli
    exact hv0 (funext (hli v (by
      ext i
      have hi := congrFun hv i
      rw [hev 0] at hi
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hi)))
  · by_cases hdeg0 : M.det.natDegree = 0
    · -- Then leading term (det at `e0` = `coeff 3` of `det M`) is 0!
      have hdet_e0 : (Matrix.of fun i m => J m e0 i).det = 0 := by
        have h3 : M.det.coeff 3 = (Matrix.of fun i m => J m e0 i).det := by
          have hcs : ∀ (S : Finset (Equiv.Perm (Fin 3))) (f : Equiv.Perm (Fin 3) → Polynomial K),
              (∑ σ ∈ S, f σ).coeff 3 = ∑ σ ∈ S, (f σ).coeff 3 :=
            fun S f => map_sum (Polynomial.lcoeff K 3) f S
          rw [Matrix.det_apply, hcs, Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hp_coeff : (∏ i : Fin 3, M (σ i) i).coeff 3 = ∏ i : Fin 3, J i e0 (σ i) := by
            simp only [M, Matrix.of_apply, Fin.prod_univ_three]
            rw [show (Polynomial.C (J 0 e0 (σ 0)) * Polynomial.X + Polynomial.C (J 0 e1 (σ 0))) *
                  (Polynomial.C (J 1 e0 (σ 1)) * Polynomial.X + Polynomial.C (J 1 e1 (σ 1))) *
                  (Polynomial.C (J 2 e0 (σ 2)) * Polynomial.X + Polynomial.C (J 2 e1 (σ 2))) =
                Polynomial.C (J 0 e0 (σ 0) * J 1 e0 (σ 1) * J 2 e0 (σ 2)) * Polynomial.X ^ 3 +
                Polynomial.C (J 0 e0 (σ 0) * J 1 e0 (σ 1) * J 2 e1 (σ 2) +
                  J 0 e0 (σ 0) * J 1 e1 (σ 1) * J 2 e0 (σ 2) +
                  J 0 e1 (σ 0) * J 1 e0 (σ 1) * J 2 e0 (σ 2)) * Polynomial.X ^ 2 +
                Polynomial.C (J 0 e0 (σ 0) * J 1 e1 (σ 1) * J 2 e1 (σ 2) +
                  J 0 e1 (σ 0) * J 1 e0 (σ 1) * J 2 e1 (σ 2) +
                  J 0 e1 (σ 0) * J 1 e1 (σ 1) * J 2 e0 (σ 2)) * Polynomial.X +
                Polynomial.C (J 0 e1 (σ 0) * J 1 e1 (σ 1) * J 2 e1 (σ 2)) by
              simp only [map_add, map_mul]; ring]
            rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
              Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
              Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
            simp
          simp [Units.smul_def, zsmul_eq_mul, hp_coeff]
        rw [← h3]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      refine ⟨e0, fun h => by have := congrFun h 0; simp [e0] at this, ?_⟩
      intro hli
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_e0
      rw [Fintype.linearIndependent_iff] at hli
      exact hv0 (funext (hli v (by
        ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv i)))
    · have hdet_ne : M.det ≠ 0 := by
        intro h; rw [h, Polynomial.natDegree_zero] at hdeg0; exact hdeg0 rfl
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root M.det (by
        rw [Polynomial.degree_eq_natDegree hdet_ne]; exact_mod_cast hdeg0)
      have hdet_t : (M.map (Polynomial.eval t)).det = 0 := by
        have := congrArg (Polynomial.eval t) (rfl : M.det = M.det)
        rw [show (M.map (Polynomial.eval t)).det = Polynomial.eval t M.det by
          rw [show Polynomial.eval t = (Polynomial.evalRingHom t : Polynomial K →+* K) from rfl,
            ← RingHom.mapMatrix_apply, ← RingHom.map_det]]
        exact ht
      refine ⟨![t, 1], fun h => by have := congrFun h 1; simp at this, ?_⟩
      intro hli
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_t
      rw [Fintype.linearIndependent_iff] at hli
      exact hv0 (funext (hli v (by
        ext i
        have hi := congrFun hv i
        rw [hev t] at hi
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hi)))

end MM345
