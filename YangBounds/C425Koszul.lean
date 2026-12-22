module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# `⟨4,2,5⟩`: the Koszul part of Satz C (C4–C6) as pure algebra

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the Koszul part of Satz C as pure algebra, used by `C425Satz.lean`. Needed for
the end theorems `yang_plus_one_all`, `plus_one_bundle`, `rank_four_two_five_eq_32`
(`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425/C425Koszul.lean` (stage E2 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Source: `erkundung/chatgpt-425-geschlossene-beweisfassung.md` §7.3, steps C4–C6. This file
contains only the polynomial algebra in `R = K[x̄₁, x̄₂, x̄₃]` (here `MvPolynomial (Fin 3) K`,
variables `X 0, X 1, X 2`); the connection with a decomposition is `C425Satz.lean`.

## Setting

For quadrics `q₀, q₁, q₂ ∈ R₂` (the prose `q̄₁, q̄₂, q̄₃`) the map `kosz q` is the model of `H`
on the eleven-dimensional part `X̄ ⊕ F y′` of `Y/D`, three times (the free entries
`c₀₁, c₀₂, c₁₂` of a skew matrix), with `F_j(E x) = x̄_j x̄` and `F_j(y′) = q̄_j`:

`term q j (w, a) = X_j · ℓ(w) + a q_j`, `ℓ(w) = ∑ w_k X_k`,
`kosz q z = (T₁(z₀) + T₂(z₁), −T₀(z₀) + T₂(z₂), −T₀(z₁) − T₁(z₂))`.

## Main results

* `finrank_kosz_zero` (C4, Koszul part): on `a = 0` the map has rank 8; its kernel is the line
  of `(x̄₂, −x̄₁, x̄₀)`.
* `piX_kosz`: composed with `(p₀, p₁, p₂) ↦ ∑ X_i p_i` the map is
  `a₀ M₀₁ + a₁ M₀₂ + a₂ M₁₂` with the minors `M_ij = X_i q_j − X_j q_i`;
  `syzygy`: `X₂ M₀₁ − X₁ M₀₂ + X₀ M₁₂ = 0` (C5).
* `minors_eq_zero_of_finrank_le_one` (C5): the minors span a space of dimension `≠ 1`.
* `exists_lin_of_minors` (C6): if all minors vanish, `q_i = X_i · v` for a linear form `v`.
* `exists_lin_of_finrank_kosz_le` (C4–C6 together): if `rk (kosz q) ≤ 9`, then
  `q_i = X_i · ℓ(w)` for some `w`. This is the form used for Satz C: the prose shows
  `h = 8 + dim ⟨M_ij⟩ ∈ {8, 10, 11}`; here only the lower bound `rk ≥ 10` outside the case
  `q_i = X_i v` is needed.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace C425

open MvPolynomial Module

universe u

/-! ## An abstract rank inequality -/

section Abstract

variable {K : Type u} [Field K] {V V₁ W U : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- If `range G₁ ⊆ range G` and `p ∘ G₁ = 0`, then `rk G₁ + rk (p ∘ G) ≤ rk G`. -/
theorem finrank_add_le_of_comp_eq_zero [FiniteDimensional K V] [FiniteDimensional K V₁]
    (G : V →ₗ[K] W) (G₁ : V₁ →ₗ[K] W) (p : W →ₗ[K] U)
    (h₁ : LinearMap.range G₁ ≤ LinearMap.range G) (h₀ : p ∘ₗ G₁ = 0) :
    finrank K (LinearMap.range G₁) + finrank K (LinearMap.range (p ∘ₗ G)) ≤
      finrank K (LinearMap.range G) := by
  set f := p ∘ₗ (LinearMap.range G).subtype with hf
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hr : LinearMap.range f = LinearMap.range (p ∘ₗ G) := by
    rw [hf, LinearMap.range_comp, Submodule.range_subtype, LinearMap.range_comp]
  have hk : (LinearMap.range G₁).comap (LinearMap.range G).subtype ≤ LinearMap.ker f := by
    intro v hv
    obtain ⟨z, hz⟩ := hv
    rw [Submodule.subtype_apply] at hz
    rw [LinearMap.mem_ker, hf, LinearMap.comp_apply, Submodule.subtype_apply, ← hz]
    exact LinearMap.congr_fun h₀ z
  have he : finrank K ((LinearMap.range G₁).comap (LinearMap.range G).subtype) =
      finrank K (LinearMap.range G₁) := (Submodule.comapSubtypeEquivOfLe h₁).finrank_eq
  have hm := Submodule.finrank_mono hk
  rw [hr] at hrn
  omega

end Abstract

/-! ## Linear forms and the model map -/

section Model

variable {K : Type u} [Field K]

/-- The linear form `ℓ(w) = ∑ w_k X_k`. -/
noncomputable def lin : (Fin 3 → K) →ₗ[K] MvPolynomial (Fin 3) K where
  toFun w := ∑ k, w k • X k
  map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

theorem lin_apply (w : Fin 3 → K) : lin w = ∑ k, w k • (X k : MvPolynomial (Fin 3) K) := rfl

theorem eval_lin (p : Fin 3 → K) (w : Fin 3 → K) : eval p (lin w) = ∑ k, w k * p k := by
  simp [lin_apply, map_sum, smul_eq_C_mul]

/-- `T_j(w, a) = X_j · ℓ(w) + a q_j`. -/
noncomputable def term (q : Fin 3 → MvPolynomial (Fin 3) K) (j : Fin 3) :
    (Fin 3 → K) × K →ₗ[K] MvPolynomial (Fin 3) K :=
  LinearMap.mulLeft K (X j) ∘ₗ lin ∘ₗ LinearMap.fst K _ _ +
    LinearMap.smulRight (LinearMap.snd K (Fin 3 → K) K) (q j)

theorem term_apply (q : Fin 3 → MvPolynomial (Fin 3) K) (j : Fin 3) (z : (Fin 3 → K) × K) :
    term q j z = X j * lin z.1 + z.2 • q j := rfl

/-- **The model of `H`** on `(X̄ ⊕ F y′)³`. -/
noncomputable def kosz (q : Fin 3 → MvPolynomial (Fin 3) K) :
    (Fin 3 → (Fin 3 → K) × K) →ₗ[K] (Fin 3 → MvPolynomial (Fin 3) K) :=
  LinearMap.pi ![term q 1 ∘ₗ LinearMap.proj 0 + term q 2 ∘ₗ LinearMap.proj 1,
    -(term q 0 ∘ₗ LinearMap.proj 0) + term q 2 ∘ₗ LinearMap.proj 2,
    -(term q 0 ∘ₗ LinearMap.proj 1) - term q 1 ∘ₗ LinearMap.proj 2]

variable (q : Fin 3 → MvPolynomial (Fin 3) K) (z : Fin 3 → (Fin 3 → K) × K)

theorem kosz_zero : kosz q z 0 = term q 1 (z 0) + term q 2 (z 1) := rfl
theorem kosz_one : kosz q z 1 = -term q 0 (z 0) + term q 2 (z 2) := rfl
theorem kosz_two : kosz q z 2 = -term q 0 (z 1) - term q 1 (z 2) := rfl

/-- `(p₀, p₁, p₂) ↦ ∑ X_i p_i`. -/
noncomputable def piX : (Fin 3 → MvPolynomial (Fin 3) K) →ₗ[K] MvPolynomial (Fin 3) K :=
  ∑ i, LinearMap.mulLeft K (X i) ∘ₗ LinearMap.proj i

theorem piX_apply (p : Fin 3 → MvPolynomial (Fin 3) K) : piX p = ∑ i, X i * p i := by
  simp [piX]

/-- The minor `M_ij = X_i q_j − X_j q_i`. -/
noncomputable def minor (i j : Fin 3) : MvPolynomial (Fin 3) K := X i * q j - X j * q i

/-- **The image of the model under `piX`** (prose C4: the contributions of `y′` project onto
the minors). -/
theorem piX_kosz :
    piX (kosz q z) = (z 0).2 • minor q 0 1 + (z 1).2 • minor q 0 2 + (z 2).2 • minor q 1 2 := by
  rw [piX_apply, Fin.sum_univ_three, kosz_zero, kosz_one, kosz_two]
  simp only [term_apply, minor, smul_eq_C_mul]
  ring

/-- **The syzygy of the minors** (prose C5). -/
theorem syzygy : X 2 * minor q 0 1 - X 1 * minor q 0 2 + X 0 * minor q 1 2 = 0 := by
  simp only [minor]
  ring

end Model

/-! ## The Koszul part: rank 8 -/

section Koszul

variable {K : Type u} [Field K] (q : Fin 3 → MvPolynomial (Fin 3) K)

/-- The inclusion `(w₀, w₁, w₂) ↦ ((w₀, 0), (w₁, 0), (w₂, 0))`. -/
noncomputable def inclW : (Fin 3 → Fin 3 → K) →ₗ[K] (Fin 3 → (Fin 3 → K) × K) :=
  LinearMap.pi fun i => LinearMap.inl K (Fin 3 → K) K ∘ₗ LinearMap.proj i

theorem inclW_apply (w : Fin 3 → Fin 3 → K) (i : Fin 3) : inclW w i = (w i, 0) := rfl

/-- The generator `(x̄₂, −x̄₁, x̄₀)` of the Koszul kernel. -/
def kvec : Fin 3 → Fin 3 → K := ![Pi.single 2 1, -Pi.single 1 1, Pi.single 0 1]

/-- **The kernel of the Koszul part** is the line of `(x̄₂, −x̄₁, x̄₀)`. -/
theorem ker_kosz_inclW_le :
    LinearMap.ker (kosz q ∘ₗ inclW) ≤ K ∙ (kvec : Fin 3 → Fin 3 → K) := by
  intro w hw
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at hw
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  rw [kosz_zero, Pi.zero_apply] at h0
  rw [kosz_one, Pi.zero_apply] at h1
  simp only [term_apply, inclW_apply, zero_smul, add_zero] at h0 h1
  -- evaluations at points with coordinates in `{0, 1}`
  have ev0 : ∀ p : Fin 3 → K, p 1 * (∑ k, w 0 k * p k) + p 2 * (∑ k, w 1 k * p k) = 0 := by
    intro p
    have := congrArg (eval p) h0
    simpa [eval_lin] using this
  have ev1 : ∀ p : Fin 3 → K, -(p 0 * (∑ k, w 0 k * p k)) + p 2 * (∑ k, w 2 k * p k) = 0 := by
    intro p
    have := congrArg (eval p) h1
    simpa [eval_lin] using this
  have a1 := ev0 ![0, 1, 0]
  have a2 := ev0 ![1, 1, 0]
  have a3 := ev0 ![0, 0, 1]
  have a4 := ev0 ![1, 0, 1]
  have a5 := ev0 ![0, 1, 1]
  have b1 := ev1 ![0, 0, 1]
  have b2 := ev1 ![1, 0, 1]
  have b3 := ev1 ![0, 1, 1]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_mul, one_mul, add_zero,
    zero_add] at a1 a2 a3 a4 a5 b1 b2 b3
  have c00 : w 0 0 = 0 := by linear_combination a2 - a1
  have c10 : w 1 0 = 0 := by linear_combination a4 - a3
  have c11 : w 1 1 = -w 0 2 := by linear_combination a5 - a1 - a3
  have c22 : w 2 2 = 0 := by linear_combination b1
  have c20 : w 2 0 = w 0 2 := by linear_combination b2 + (a2 - a1) - b1
  have c21 : w 2 1 = 0 := by linear_combination b3 - b1
  rw [Submodule.mem_span_singleton]
  refine ⟨w 0 2, ?_⟩
  funext i k
  fin_cases i <;> fin_cases k <;>
    simp [kvec, c00, a1, c10, c11, a3, c20, c21, c22]

/-- **The Koszul part has rank at least 8** (prose C4: `1 → 9 → 18 → 10`, the differential
has rank 8). -/
theorem eight_le_finrank_kosz_inclW : 8 ≤ finrank K (LinearMap.range (kosz q ∘ₗ inclW)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (kosz q ∘ₗ inclW)
  have hdim : finrank K (Fin 3 → Fin 3 → K) = 9 := by
    rw [Module.finrank_pi_fintype]
    simp
  have hk : finrank K (LinearMap.ker (kosz q ∘ₗ inclW)) ≤ 1 :=
    (Submodule.finrank_mono (ker_kosz_inclW_le q)).trans (finrank_span_le_card _ |>.trans
      (by simp))
  omega

/-- `piX ∘ (Koszul part) = 0`. -/
theorem piX_kosz_inclW : piX ∘ₗ kosz q ∘ₗ inclW = (0 : (Fin 3 → Fin 3 → K) →ₗ[K] _) := by
  refine LinearMap.ext fun w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, piX_kosz]
  simp [inclW_apply]

end Koszul

/-! ## The minors -/

section Minors

variable {K : Type u} [Field K] (q : Fin 3 → MvPolynomial (Fin 3) K)

/-- The three minors lie in the image of `piX ∘ kosz q`. -/
theorem minor_mem_range (i j : Fin 3) (hij : (i, j) = (0, 1) ∨ (i, j) = (0, 2) ∨ (i, j) = (1, 2)) :
    minor q i j ∈ LinearMap.range (piX ∘ₗ kosz q) := by
  rcases hij with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · refine ⟨![(0, 1), (0, 0), (0, 0)], ?_⟩
    rw [LinearMap.comp_apply, piX_kosz]
    simp
  · refine ⟨![(0, 0), (0, 1), (0, 0)], ?_⟩
    rw [LinearMap.comp_apply, piX_kosz]
    simp
  · refine ⟨![(0, 0), (0, 0), (0, 1)], ?_⟩
    rw [LinearMap.comp_apply, piX_kosz]
    simp

/-- **The minors do not span a line** (prose C5): if the image of `piX ∘ kosz q` has
dimension at most 1, all three minors vanish. The syzygy turns a common factor `C` into
`(γ₀₁ X₂ − γ₀₂ X₁ + γ₁₂ X₀) C = 0`, and `MvPolynomial` is a domain. -/
theorem minors_eq_zero_of_finrank_le_one
    (h : finrank K (LinearMap.range (piX ∘ₗ kosz q)) ≤ 1) :
    minor q 0 1 = 0 ∧ minor q 0 2 = 0 ∧ minor q 1 2 = 0 := by
  obtain ⟨c0, hC⟩ := finrank_le_one_iff.mp h
  obtain ⟨g1, hg1⟩ := hC ⟨_, minor_mem_range q 0 1 (Or.inl rfl)⟩
  obtain ⟨g2, hg2⟩ := hC ⟨_, minor_mem_range q 0 2 (Or.inr (Or.inl rfl))⟩
  obtain ⟨g3, hg3⟩ := hC ⟨_, minor_mem_range q 1 2 (Or.inr (Or.inr rfl))⟩
  have e1 : minor q 0 1 = g1 • (c0 : MvPolynomial (Fin 3) K) := by
    have := congrArg Subtype.val hg1
    rw [Submodule.coe_smul] at this
    exact this.symm
  have e2 : minor q 0 2 = g2 • (c0 : MvPolynomial (Fin 3) K) := by
    have := congrArg Subtype.val hg2
    rw [Submodule.coe_smul] at this
    exact this.symm
  have e3 : minor q 1 2 = g3 • (c0 : MvPolynomial (Fin 3) K) := by
    have := congrArg Subtype.val hg3
    rw [Submodule.coe_smul] at this
    exact this.symm
  have hs := syzygy q
  rw [e1, e2, e3] at hs
  have hprod : (C g1 * X 2 - C g2 * X 1 + C g3 * X 0) * (c0 : MvPolynomial (Fin 3) K) = 0 := by
    rw [← hs]
    simp only [smul_eq_C_mul]
    ring
  rcases mul_eq_zero.mp hprod with hl | hc
  · have v2 := congrArg (eval ![0, 0, 1]) hl
    have v1 := congrArg (eval ![0, 1, 0]) hl
    have v0 := congrArg (eval ![1, 0, 0]) hl
    simp at v0 v1 v2
    rw [e1, e2, e3, v0, v1, v2]
    simp
  · rw [e1, e2, e3, hc]
    simp

end Minors

/-! ## Vanishing minors: `q_i = X_i v` -/

section Divisibility

variable {K : Type u} [Field K]

/-- If `X_i · v` is homogeneous of degree `n + 1`, then `v` is homogeneous of degree `n`. -/
theorem isHomogeneous_of_X_mul {v : MvPolynomial (Fin 3) K} {i : Fin 3} {n : ℕ}
    (h : (X i * v).IsHomogeneous (n + 1)) : v.IsHomogeneous n := by
  intro d hd
  have h' := h (d := Finsupp.single i 1 + d) (by rwa [coeff_X_mul])
  rw [map_add, Finsupp.weight_single] at h'
  simp at h'
  omega

/-- **Vanishing minors** (prose C6): if `X₀ q₁ = X₁ q₀` and `X₀ q₂ = X₂ q₀` and `q₀` is a
quadric, then `q_i = X_i ℓ(w)` for some `w`. `X₀` is prime and does not divide `X₁`, `X₂`. -/
theorem exists_lin_of_minors (q : Fin 3 → MvPolynomial (Fin 3) K) (hq : (q 0).IsHomogeneous 2)
    (h01 : minor q 0 1 = 0) (h02 : minor q 0 2 = 0) : ∃ w, ∀ i, q i = X i * lin w := by
  have e01 : X 0 * q 1 = X 1 * q 0 := sub_eq_zero.mp h01
  have e02 : X 0 * q 2 = X 2 * q 0 := sub_eq_zero.mp h02
  have hd : (X 0 : MvPolynomial (Fin 3) K) ∣ X 1 * q 0 := ⟨q 1, e01.symm⟩
  rcases (prime_X (R := K) (i := (0 : Fin 3))).dvd_or_dvd hd with h | ⟨v, hv⟩
  · exact absurd (X_dvd_X.mp h) (by decide)
  have hX0 : (X 0 : MvPolynomial (Fin 3) K) ≠ 0 := X_ne_zero 0
  have q1 : q 1 = X 1 * v := by
    apply mul_left_cancel₀ hX0
    rw [e01, hv]
    ring
  have q2 : q 2 = X 2 * v := by
    apply mul_left_cancel₀ hX0
    rw [e02, hv]
    ring
  have hv1 : v.IsHomogeneous 1 := isHomogeneous_of_X_mul (i := 0) (by rw [← hv]; exact hq)
  have hmem : v ∈ Submodule.span K (Set.range (X : Fin 3 → MvPolynomial (Fin 3) K)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hv1
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
  refine ⟨w, fun i => ?_⟩
  have hl : lin w = v := hw
  fin_cases i
  · simpa [hl] using hv
  · simpa [hl] using q1
  · simpa [hl] using q2

end Divisibility

/-! ## C4–C6 together -/

section Main

variable {K : Type u} [Field K]

/-- **C4–C6** (prose §7.3): if the model map has rank at most 9, then `q_i = X_i ℓ(w)` for
some `w`. The Koszul part has rank 8 (`eight_le_finrank_kosz_inclW`) and lies in the kernel of
`piX`; so `piX ∘ kosz q` has rank at most 1, the minors vanish
(`minors_eq_zero_of_finrank_le_one`) and `exists_lin_of_minors` applies. -/
theorem exists_lin_of_finrank_kosz_le (q : Fin 3 → MvPolynomial (Fin 3) K)
    (hq : (q 0).IsHomogeneous 2) (h : finrank K (LinearMap.range (kosz q)) ≤ 9) :
    ∃ w, ∀ i, q i = X i * lin w := by
  have h8 := eight_le_finrank_kosz_inclW q
  have hadd := finrank_add_le_of_comp_eq_zero (kosz q) (kosz q ∘ₗ inclW) piX
    (LinearMap.range_comp_le_range _ _) (by rw [← LinearMap.comp_assoc]; exact piX_kosz_inclW q)
  obtain ⟨h01, h02, -⟩ := minors_eq_zero_of_finrank_le_one q (by omega)
  exact exists_lin_of_minors q hq h01 h02

end Main

end C425
end YangBounds

#print axioms YangBounds.C425.finrank_add_le_of_comp_eq_zero
#print axioms YangBounds.C425.piX_kosz
#print axioms YangBounds.C425.syzygy
#print axioms YangBounds.C425.ker_kosz_inclW_le
#print axioms YangBounds.C425.eight_le_finrank_kosz_inclW
#print axioms YangBounds.C425.minors_eq_zero_of_finrank_le_one
#print axioms YangBounds.C425.exists_lin_of_minors
#print axioms YangBounds.C425.exists_lin_of_finrank_kosz_le
