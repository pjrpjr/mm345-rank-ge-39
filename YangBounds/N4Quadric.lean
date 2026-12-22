module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.RectGeneric

@[expose] public section

/-!
# `⟨4,2,m⟩`: the quadric closure (QS) in polar form

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the quadric closure (QS) for `⟨4,2,m⟩`; first step of the `n = 4` chain, also
used by `PlusOneQuadric.lean`. Needed for the end theorems `yang_plus_one_all`, `plus_one_bundle`,
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-n4/N4Quadric.lean` (stage 1 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Source: the proof proposal `erkundung/n2n/chatgpt-n4-beweisfassung.md`, §3.1 (the return
identity (R)) and §3.2 (the quadric closure (QS)). Everything in this file holds for
`n = d + 1` arbitrary; nothing uses `n = 4`.

The return identity (R) for arbitrary vectors is `Rect.polar_return` from the rectangle package
(`paket-rechteck/RectKern.lean`); it is used unchanged.

## Main results

* `polar_zero` (prose §3.2, first paragraph): over a field with a derivation, let `E` be
  injective with (S) `β_t(v (E x)ᵀ) = μ_t α_t(x pᵀ)`, and let `ξ_j, ξ'_j` (`j ∈ ι`) be vectors
  with `μ_t ∑_j a_t(ξ_j) a_t(ξ'_j) = 0` for all `t`. Then the polar vector
  `∑_j (f(ξ_j) ξ'_j + f(ξ'_j) ξ_j)` vanishes for every linear form `f`. This is the step
  `(Q₀ + Q₀ᵀ) Eᵀ = 0 ⟹ Q₀ + Q₀ᵀ = 0` of the prose.
* `QuadPolar alg`: the conclusion of `polar_zero`, stated for a normalized decomposition with
  `b_t(E x) = μ_t a_t(x)`; `quadPolar_genAlgR`: it holds at the generic point of every
  decomposition over every field.
* `quad_vanish` (prose §3.2, second paragraph): under `QuadPolar`, the quadric
  `q(f) = ∑_j f(ξ_j) f(ξ'_j)` vanishes on every linear form `f`, in every characteristic. The
  active forms `a_t` (`μ_t ≠ 0`) span the dual space (`span_active_eq_top`), `q` is additive by
  the polar identity, and `q(c f) = c² q(f)`.
* `quadric_injective` (prose (QS)): the map `Sym² X → F^r`, `x x' ↦ μ ⊙ a(x) ⊙ a(x')`, is
  injective; in coordinates: an upper triangular coefficient matrix `c` with
  `μ_t ∑_{i,j} c_{ij} a_{t,i} a_{t,j} = 0` for all `t` is zero.

## Deviations from the prose

1. **Polar form first.** The prose states (QS) for a quadric `q₀ = ∑_{i≤j} q_{ij} e_i e_j` and
   splits by the characteristic. Here the quadric is any finite sum `∑_j ξ_j ξ'_j` of products
   of vectors, and the argument does not split: the polar identity makes `q` additive in every
   characteristic, and an additive, quadratically homogeneous function vanishing on a spanning
   set vanishes everywhere. In characteristic `≠ 2` this is the prose's direct argument; in
   characteristic 2 it is the prose's argument for the diagonal part.
2. **`Eᵀ` has a right inverse, used row by row.** The prose cancels `Eᵀ` in
   `(Q₀ + Q₀ᵀ) Eᵀ = 0`. Here a linear combination of the rows of (R) is `E` applied to the polar
   vector, and `E` is injective.
3. **Generic point instead of `K(z)`**, as in the square and rectangle packages: the
   derivation is `∂/∂T₀₁` on the function field in the entries of `S` and `T`, not `d/dz` on
   `K(z)` with `p = (1, z)`.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace N4

open Module YangN4Haupt Matrix Rect Square
open YangN3Teil2 (outer outer_apply)
open SatzC444 (IsDeriv)

universe u

/-! ## Linear forms on `F^n` as dot products -/

section Forms

variable {F : Type u} [Field F] {n : ℕ}

/-- The coordinate vector of a linear form. -/
def fvec (f : Module.Dual F (Fin n → F)) : Fin n → F := fun i => f (Pi.single i 1)

theorem dual_eq_dotProduct (f : Module.Dual F (Fin n → F)) (x : Fin n → F) :
    f x = fvec f ⬝ᵥ x := by
  conv_lhs => rw [pi_eq_sum_univ x]
  rw [map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, fvec, mul_comm]
  congr 2
  funext j
  simp only [Pi.single_apply, eq_comm]

theorem vecMul_outer {a b : ℕ} (φ : Fin a → F) (x : Fin a → F) (y : Fin b → F) :
    φ ᵥ* outer x y = (φ ⬝ᵥ x) • y := by
  funext j
  simp only [Matrix.vecMul, dotProduct, outer_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Forms

/-! ## The polar identity from (R) -/

section Polar

variable {F : Type u} [Field F] {d m r : ℕ} (alg : BilinearAlgorithm F (d + 1) 2 m r)
variable {D : F → F}

/-- **The polar identity** (prose §3.2): from (R), a quadric with `μ_t q(a_t) = 0` for all `t`
has vanishing polar vector. See the module documentation. -/
theorem polar_zero (hD : IsDeriv D)
    (hα : ∀ t i j, D (alg.alpha t (unitMatrix i j)) = 0)
    (hβ : ∀ t i j, D (alg.beta t (unitMatrix i j)) = 0)
    (p v : Fin 2 → F) (hpv : p ⬝ᵥ v = 0) (hc : (fun j => D (p j)) ⬝ᵥ v ≠ 0)
    (E : (Fin (d + 1) → F) →ₗ[F] (Fin m → F)) (hE : Function.Injective E) (μ : Fin r → F)
    (hS : ∀ t x, alg.beta t (outer v (E x)) = μ t * alg.alpha t (outer x p))
    {ι : Type} [Fintype ι] (ξ ξ' : ι → Fin (d + 1) → F)
    (hq : ∀ t, μ t * ∑ j, alg.alpha t (outer (ξ j) p) * alg.alpha t (outer (ξ' j) p) = 0)
    (f : Module.Dual F (Fin (d + 1) → F)) :
    ∑ j, (f (ξ j) • ξ' j + f (ξ' j) • ξ j) = 0 := by
  classical
  -- the constant `c = p·Dv = -(Dp·v) ≠ 0`
  have hc' : p ⬝ᵥ (fun j => D (v j)) ≠ 0 := by
    have h0 : D (p ⬝ᵥ v) = 0 := by rw [hpv, hD.map_zero]
    rw [hD.map_dotProduct] at h0
    intro h
    apply hc
    linear_combination h0 - h
  set c := p ⬝ᵥ (fun j => D (v j)) with hcdef
  -- (R) summed over the quadric: the left side vanishes term by term
  have hsum : ∑ j, ∑ t, (D (μ t) * (alg.alpha t (outer (ξ j) p) *
      alg.alpha t (outer (ξ' j) p))) • alg.coeff t = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    by_cases ht : μ t = 0
    · rw [ht, hD.map_zero, zero_mul, zero_smul]
    · rw [(mul_eq_zero.mp (hq t)).resolve_left ht, mul_zero, zero_smul]
  have hN : c • ∑ j, (outer (ξ j) (E (ξ' j)) + outer (ξ' j) (E (ξ j))) = 0 := by
    rw [Finset.smul_sum, ← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [polar_return alg hD hα hβ p v hpv E μ hS]
  have hN0 := (smul_eq_zero.mp hN).resolve_left hc'
  -- the row combination with the coordinates of `f` is `E` of the polar vector
  have hrow := congrArg (fun M => fvec f ᵥ* M) hN0
  simp only [Matrix.vecMul_sum, Matrix.vecMul_add, vecMul_outer, Matrix.vecMul_zero] at hrow
  apply hE
  rw [map_zero, map_sum, ← hrow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, dual_eq_dotProduct f, dual_eq_dotProduct f]

end Polar

/-! ## The polar property of a normalized decomposition -/

section Abstract

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- **The polar property** of a normalized decomposition: for an injective `E` with
`b_t(E x) = μ_t a_t(x)` and a quadric `∑_j ξ_j ξ'_j` with `μ_t ∑_j a_t(ξ_j) a_t(ξ'_j) = 0`
for all `t`, the polar vector `∑_j (f(ξ_j) ξ'_j + f(ξ'_j) ξ_j)` vanishes for every `f`. -/
def QuadPolar : Prop :=
  ∀ (E : (Fin (d + 1) → K) →ₗ[K] (Fin m → K)) (μ : Fin r → K), Function.Injective E →
    (∀ t x, alg.beta t (emb (E x)) = μ t * aform alg t x) →
    ∀ (ι : Type) [Fintype ι] (ξ ξ' : ι → Fin (d + 1) → K),
      (∀ t, μ t * ∑ j, aform alg t (ξ j) * aform alg t (ξ' j) = 0) →
      ∀ f : Module.Dual K (Fin (d + 1) → K), ∑ j, (f (ξ j) • ξ' j + f (ξ' j) • ξ j) = 0

/-- **The active forms span** (prose §3.2): for an injective `E` with `b_t(E x) = μ_t a_t(x)`,
the forms `a_t` with `μ_t ≠ 0` span the dual space, because `b ∘ E = diag(μ) a` is
injective. -/
theorem span_active_eq_top (E : (Fin (d + 1) → K) →ₗ[K] (Fin m → K)) (μ : Fin r → K)
    (hE : Function.Injective E) (hS : ∀ t x, alg.beta t (emb (E x)) = μ t * aform alg t x) :
    Submodule.span K {f | ∃ t, μ t ≠ 0 ∧ aform alg t = f} = ⊤ := by
  refine Submodule.span_eq_top_of_ne_zero fun x hx => ?_
  by_contra h
  push Not at h
  apply hx
  apply hE
  apply bmap_injective alg
  funext t
  rw [map_zero, map_zero, Pi.zero_apply, bmap_apply, hS]
  by_cases ht : μ t = 0
  · rw [ht, zero_mul]
  · rw [h _ ⟨t, ht, rfl⟩, mul_zero]

/-- **(QS) as vanishing of the quadric** (prose §3.2): under `QuadPolar`, a quadric
`q(f) = ∑_j f(ξ_j) f(ξ'_j)` with `μ_t q(a_t) = 0` for all `t` vanishes on every linear form,
in every characteristic. -/
theorem quad_vanish (hQ : QuadPolar alg) (E : (Fin (d + 1) → K) →ₗ[K] (Fin m → K))
    (μ : Fin r → K) (hE : Function.Injective E)
    (hS : ∀ t x, alg.beta t (emb (E x)) = μ t * aform alg t x)
    {ι : Type} [Fintype ι] (ξ ξ' : ι → Fin (d + 1) → K)
    (hq : ∀ t, μ t * ∑ j, aform alg t (ξ j) * aform alg t (ξ' j) = 0)
    (f : Module.Dual K (Fin (d + 1) → K)) : ∑ j, f (ξ j) * f (ξ' j) = 0 := by
  classical
  have hP := hQ E μ hE hS ι ξ ξ' hq
  -- `q(f + g) = q(f) + q(g) + g(P(f))` and `P(f) = 0`
  have hadd : ∀ f g : Module.Dual K (Fin (d + 1) → K), ∑ j, (f + g) (ξ j) * (f + g) (ξ' j) =
      ∑ j, f (ξ j) * f (ξ' j) + ∑ j, g (ξ j) * g (ξ' j) := by
    intro f g
    have h := congrArg g (hP f)
    rw [map_sum, map_zero] at h
    rw [← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.add_apply, map_add, map_smul, smul_eq_mul]
    ring
  let Z : Submodule K (Module.Dual K (Fin (d + 1) → K)) :=
    { carrier := {f | ∑ j, f (ξ j) * f (ξ' j) = 0}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg => by
        simp only [Set.mem_ofPred_eq] at hf hg ⊢
        rw [hadd, hf, hg, add_zero]
      smul_mem' := fun c f hf => by
        simp only [Set.mem_ofPred_eq] at hf ⊢
        simp only [LinearMap.smul_apply, smul_eq_mul]
        rw [show ∑ j, c * f (ξ j) * (c * f (ξ' j)) = c * c * ∑ j, f (ξ j) * f (ξ' j) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hf, mul_zero] }
  have hspan : Submodule.span K {f | ∃ t, μ t ≠ 0 ∧ aform alg t = f} ≤ Z := by
    rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact (mul_eq_zero.mp (hq t)).resolve_left ht
  rw [span_active_eq_top alg E μ hE hS, top_le_iff] at hspan
  have hf : f ∈ Z := by rw [hspan]; exact Submodule.mem_top
  exact hf

/-- **(QS)** (prose §3.2): the map `Sym² X → F^r`, `x x' ↦ μ ⊙ a(x) ⊙ a(x')`, is injective. In
coordinates: an upper triangular coefficient matrix `c` (`c_{ij} = 0` for `j < i`) with
`μ_t ∑_{i,j} c_{ij} a_{t,i} a_{t,j} = 0` for all `t` is zero. -/
theorem quadric_injective (hQ : QuadPolar alg) (E : (Fin (d + 1) → K) →ₗ[K] (Fin m → K))
    (μ : Fin r → K) (hE : Function.Injective E)
    (hS : ∀ t x, alg.beta t (emb (E x)) = μ t * aform alg t x)
    (c : Fin (d + 1) → Fin (d + 1) → K) (hc : ∀ i j, j < i → c i j = 0)
    (hq : ∀ t, μ t * ∑ i, ∑ j, c i j * avecsR alg t i * avecsR alg t j = 0) : c = 0 := by
  classical
  set e : Fin (d + 1) → Fin (d + 1) → K := fun i => Pi.single i 1 with he
  let ξ : Fin (d + 1) × Fin (d + 1) → Fin (d + 1) → K := fun ij => c ij.1 ij.2 • e ij.1
  let ξ' : Fin (d + 1) × Fin (d + 1) → Fin (d + 1) → K := fun ij => e ij.2
  have hae : ∀ t i, aform alg t (e i) = avecsR alg t i := by
    intro t i
    rw [aform_apply, Finset.sum_eq_single i]
    · simp [he]
    · intro j _ hj
      simp [he, hj]
    · simp
  have hq' : ∀ t, μ t * ∑ j, aform alg t (ξ j) * aform alg t (ξ' j) = 0 := by
    intro t
    rw [← hq t, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [ξ, ξ', map_smul, smul_eq_mul, hae]
  -- coordinate forms
  let ev : Fin (d + 1) → Module.Dual K (Fin (d + 1) → K) := fun a => LinearMap.proj a
  have hev : ∀ a i, ev a (e i) = if a = i then 1 else 0 := by
    intro a i
    simp [ev, he, Pi.single_apply]
  -- double sums of `c` against coordinate indicators
  have hsum2 : ∀ a b, ∑ i, ∑ j, (if a = i then (1 : K) else 0) * (if b = j then 1 else 0) *
      c i j = c a b := by
    intro a b
    simp only [ite_mul, one_mul, zero_mul]
    simp [Finset.sum_ite_eq]
  -- diagonal: `q(e_a^*) = c_{aa}`
  have hdiag : ∀ a, c a a = 0 := by
    intro a
    have h := quad_vanish alg hQ E μ hE hS ξ ξ' hq' (ev a)
    rw [Fintype.sum_prod_type] at h
    have e1 : ∑ i, ∑ j, ev a (ξ (i, j)) * ev a (ξ' (i, j)) = ∑ i, ∑ j,
        (if a = i then (1 : K) else 0) * (if a = j then 1 else 0) * c i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [ξ, ξ', map_smul, smul_eq_mul, hev]
      ring
    rw [← hsum2 a a, ← e1, h]
  -- off the diagonal: `e_b^*(P(e_a^*)) = c_{ab} + c_{ba}`
  have hoff : ∀ a b, c a b + c b a = 0 := by
    intro a b
    have h := congrArg (ev b) (hQ E μ hE hS _ ξ ξ' hq' (ev a))
    rw [map_sum, map_zero, Fintype.sum_prod_type] at h
    have e1 : ∑ i, ∑ j, ev b (ev a (ξ (i, j)) • ξ' (i, j) + ev a (ξ' (i, j)) • ξ (i, j)) =
        ∑ i, ∑ j, ((if a = i then (1 : K) else 0) * (if b = j then 1 else 0) * c i j +
          (if b = i then (1 : K) else 0) * (if a = j then 1 else 0) * c i j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [ξ, ξ', map_add, map_smul, smul_eq_mul, hev]
      ring
    simp only [Finset.sum_add_distrib] at e1
    rw [← hsum2 a b, ← hsum2 b a, ← e1, h]
  funext i j
  rcases lt_trichotomy i j with h | h | h
  · have := hoff i j
    rw [hc j i h, add_zero] at this
    exact this
  · subst h; exact hdiag i
  · exact hc i j h

end Abstract

/-! ## The polar property at the generic point -/

section Generic

variable {K : Type u} [Field K] {d m r : ℕ}

/-- **`QuadPolar` at the generic point**: over every field `K`, the generic normal form of a
decomposition of `⟨n,2,m⟩` has the polar property (prose §3.1–§3.2 with `D = ∂/∂T₀₁`). -/
theorem quadPolar_genAlgR (alg : BilinearAlgorithm K (d + 1) 2 m r) :
    QuadPolar (genAlgR alg) := by
  classical
  intro e μ he hSe ι _ ξ ξ' hq f
  set w0 : Var d := Sum.inr (0, 1) with hw0
  have hD := isDeriv_Dg K d w0
  set algL := alg.baseChange (GField K d) with halgL
  have hS := isUnit_det_Sg K d
  set S := Sg K d with hSdef
  let E : (Fin (d + 1) → GField K d) →ₗ[GField K d] (Fin m → GField K d) :=
    e ∘ₗ Matrix.mulVecLin S⁻¹
  have hSinv : ∀ x, S⁻¹ *ᵥ (S *ᵥ x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS, Matrix.one_mulVec]
  have hav : ∀ t x, aform (genAlgR alg) t x = algL.alpha t (outer (S *ᵥ x) (prow K d)) :=
    fun t x => genAlgR_avecs alg t x
  -- the form `f ∘ S⁻¹`
  let f' : Module.Dual (GField K d) (Fin (d + 1) → GField K d) :=
    f ∘ₗ Matrix.mulVecLin S⁻¹
  have hf' : ∀ x, f' (S *ᵥ x) = f x := fun x => by
    simp only [f', LinearMap.comp_apply, Matrix.mulVecLin_apply, hSinv]
  have h := polar_zero algL hD ?_ ?_ (prow K d) (vT K d) (prow_dot_vT K d) ?_ E ?_ μ ?_
    (fun j => S *ᵥ ξ j) (fun j => S *ᵥ ξ' j) ?_ f'
  · -- transport back with `S⁻¹`
    have h2 := congrArg (fun y => S⁻¹ *ᵥ y) h
    simp only [Matrix.mulVec_sum, Matrix.mulVec_add, Matrix.mulVec_smul, hSinv, hf',
      Matrix.mulVec_zero] at h2
    exact h2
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
    have h1 : S⁻¹ *ᵥ x = S⁻¹ *ᵥ y := he hxy
    have h2 := congrArg (fun z => S *ᵥ z) h1
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS] using h2
  · intro t x
    have h := hSe t (S⁻¹ *ᵥ x)
    rw [genAlgR_beta_emb, hav, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS,
      Matrix.one_mulVec] at h
    exact h
  · intro t
    have h := hq t
    simp only [hav] at h
    exact h

end Generic

end N4
end YangBounds

/-! ## Axiom check (output appears in the build log)

Expected for each: `[propext, Classical.choice, Quot.sound]`. -/

#print axioms YangBounds.N4.polar_zero
#print axioms YangBounds.N4.span_active_eq_top
#print axioms YangBounds.N4.quad_vanish
#print axioms YangBounds.N4.quadric_injective
#print axioms YangBounds.N4.quadPolar_genAlgR
