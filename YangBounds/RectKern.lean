module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.SatzC444Kern

@[expose] public section

/-!
# Rectangular formats `⟨n,2,m⟩`: the polar return identity (R) and the end step (14)

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the polar return identity (R) and the end step (14) with `m` columns, used by
`RectGeneric.lean`. Needed for the end theorems `yang_plus_one_all`, `plus_one_bundle`,
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-rechteck/RectKern.lean` (stage 1 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Source: the proof proposal `erkundung/n2n/chatgpt-rechteck-dreierkette.md`, §3.1 (the identity
(R) for an embedding `E`) and §3.4 (the contradiction (14), also in characteristic 2).

The derivation calculus (`SatzC444.IsDeriv`, `IsDeriv.form_outer`) comes unchanged from
`SatzC444Kern.lean`; `identD_rect` is `SatzC444.identD` (and `Square.identD`) with `m` columns.

## Statement (`satzR_kern`)

Let `F` be a field with a derivation `D`, and `alg` a decomposition of `⟨n,2,m⟩` over `F`,
`n = d + 1`, whose linear forms are constant under `D`. Let `p, v ∈ F²` with `p·v = 0` and
`(Dp)·v ≠ 0`. Let `E : Fⁿ → F^m` be injective and linear, `μ_t ∈ F` with
`β_t(v (E x)ᵀ) = μ_t α_t(x pᵀ)` (prose (S_y)), and let `ξ₀, ξ₁, ξ₂ ∈ Fⁿ` be linearly independent
with `μ_t (a_t(ξ₀) a_t(ξ₂) − a_t(ξ₁)²) = 0` for all `t`, `a_t(x) = α_t(x pᵀ)` (prose (13)).
Then `False`.

There is no length condition: the quadric is given, not counted.

## Deviations from the prose

1. **(R) for arbitrary vectors directly.** The prose derives (R) for constant basis vectors and
   extends it bilinearly. Here (R) (`hKl` in the proof) is derived for arbitrary `x, x'` at once:
   the term `β_t(v (E (Dx))ᵀ) = μ_t α_t((Dx) pᵀ)` from (S) cancels the derivative of `x`.
2. **The contradiction by independence.** The prose applies a linear form `ℓ` with
   `ℓ(ξ₀) = 1`, `ℓ(ξ₁) = ℓ(ξ₂) = 0` to (14). Here each column `j` of (14) is the linear relation
   `(Eξ₂)_j ξ₀ − 2 (Eξ₁)_j ξ₁ + (Eξ₀)_j ξ₂ = 0`, so `Eξ₂ = 0`; the same argument.
3. **`μ_t = 0`.** Then `D μ_t = D 0 = 0`; no hypothesis on such terms is needed (in the square
   case the extra hypothesis `hb` serves only the characteristic-2 spanning argument, which is
   not used here).

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace Rect

open Module YangN4Haupt Matrix
open YangN3Teil2 (outer outer_apply outer_mul outer_smul_right)
open SatzC444 (IsDeriv)

universe u

section Core

variable {F : Type u} [Field F] {d m r : ℕ} (alg : BilinearAlgorithm F (d + 1) 2 m r)

/-- **(D)** for `⟨n,2,m⟩`, `n = d + 1`: `∑_t α_t(u qᵀ) β_t(z wᵀ) C_t = (q·z) u wᵀ`. -/
theorem identD_rect (u : Fin (d + 1) → F) (q z : Fin 2 → F) (w : Fin m → F) :
    ∑ t, (alg.alpha t (outer u q) * alg.beta t (outer z w)) • alg.coeff t =
      (q ⬝ᵥ z) • outer u w := by
  rw [← alg.correct, outer_mul]
  have h : q ᵥ* outer z w = (q ⬝ᵥ z) • w := by
    ext l
    simp only [Matrix.vecMul, dotProduct, outer_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, outer_smul_right]

variable {D : F → F}

/-- **The polar return identity (R)** (prose §3.1), for arbitrary `x, x'`:
`∑_t Dμ_t a_t(x) a_t(x') C_t = (p·Dv) (x (Ex')ᵀ + x' (Ex)ᵀ)`. -/
theorem polar_return (hD : IsDeriv D)
    (hα : ∀ t i j, D (alg.alpha t (unitMatrix i j)) = 0)
    (hβ : ∀ t i j, D (alg.beta t (unitMatrix i j)) = 0)
    (p v : Fin 2 → F) (hpv : p ⬝ᵥ v = 0)
    (E : (Fin (d + 1) → F) →ₗ[F] (Fin m → F)) (μ : Fin r → F)
    (hS : ∀ t x, alg.beta t (outer v (E x)) = μ t * alg.alpha t (outer x p))
    (x x' : Fin (d + 1) → F) :
    ∑ t, (D (μ t) * (alg.alpha t (outer x p) * alg.alpha t (outer x' p))) • alg.coeff t =
      (p ⬝ᵥ (fun j => D (v j))) • (outer x (E x') + outer x' (E x)) := by
  have hcrel : (fun j => D (p j)) ⬝ᵥ v = -(p ⬝ᵥ (fun j => D (v j))) := by
    have h0 : D (p ⬝ᵥ v) = 0 := by rw [hpv, hD.map_zero]
    rw [hD.map_dotProduct] at h0
    linear_combination h0
  set Dp : Fin 2 → F := fun j => D (p j) with hDp
  set Dv : Fin 2 → F := fun j => D (v j) with hDv
  set Dx : Fin (d + 1) → F := fun i => D (x i) with hDx
  set DEx : Fin m → F := fun j => D (E x j) with hDEx
  -- the derivative of (S) at `x`
  have hS' : ∀ t, alg.beta t (outer Dv (E x)) + alg.beta t (outer v DEx) =
      D (μ t) * alg.alpha t (outer x p) +
        μ t * (alg.alpha t (outer Dx p) + alg.alpha t (outer x Dp)) := by
    intro t
    have h := congrArg D (hS t x)
    rw [hD.form_outer _ (hβ t), hD.mul, hD.form_outer _ (hα t)] at h
    rw [h]
    ring
  have key : ∀ t, D (μ t) * (alg.alpha t (outer x p) * alg.alpha t (outer x' p)) =
      alg.alpha t (outer x' p) * alg.beta t (outer Dv (E x)) +
        alg.alpha t (outer x' p) * alg.beta t (outer v DEx) -
        alg.alpha t (outer x' p) * alg.beta t (outer v (E Dx)) -
        alg.alpha t (outer x Dp) * alg.beta t (outer v (E x')) := by
    intro t
    linear_combination (-(alg.alpha t (outer x' p))) * hS' t +
      alg.alpha t (outer x' p) * hS t Dx + alg.alpha t (outer x Dp) * hS t x'
  simp_rw [key, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [identD_rect, identD_rect, identD_rect, identD_rect, hpv, hcrel, zero_smul, zero_smul,
    add_zero, sub_zero, neg_smul, sub_neg_eq_add, smul_add]
  exact add_comm _ _

/-- **The end step (14)** (prose §3.4): an injective `E` with (S) and an independent chain
`ξ₀, ξ₁, ξ₂` with the quadric relation (13) are impossible. See the module documentation. -/
theorem satzR_kern (hD : IsDeriv D)
    (hα : ∀ t i j, D (alg.alpha t (unitMatrix i j)) = 0)
    (hβ : ∀ t i j, D (alg.beta t (unitMatrix i j)) = 0)
    (p v : Fin 2 → F) (hpv : p ⬝ᵥ v = 0) (hc : (fun j => D (p j)) ⬝ᵥ v ≠ 0)
    (E : (Fin (d + 1) → F) →ₗ[F] (Fin m → F)) (hE : Function.Injective E) (μ : Fin r → F)
    (hS : ∀ t x, alg.beta t (outer v (E x)) = μ t * alg.alpha t (outer x p))
    (ξ : Fin 3 → Fin (d + 1) → F) (hξ : LinearIndependent F ξ)
    (hq : ∀ t, μ t * (alg.alpha t (outer (ξ 0) p) * alg.alpha t (outer (ξ 2) p) -
      alg.alpha t (outer (ξ 1) p) ^ 2) = 0) : False := by
  classical
  -- the constant `c = p·Dv = -(Dp·v) ≠ 0`
  have hc' : p ⬝ᵥ (fun j => D (v j)) ≠ 0 := by
    have h0 : D (p ⬝ᵥ v) = 0 := by rw [hpv, hD.map_zero]
    rw [hD.map_dotProduct] at h0
    intro h
    apply hc
    linear_combination h0 - h
  set c := p ⬝ᵥ (fun j => D (v j)) with hcdef
  have hR := polar_return alg hD hα hβ p v hpv E μ hS
  -- contract (R) with the quadric: every term vanishes
  have hsum : ∑ t, (D (μ t) * (alg.alpha t (outer (ξ 0) p) * alg.alpha t (outer (ξ 2) p) -
      alg.alpha t (outer (ξ 1) p) ^ 2)) • alg.coeff t = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : μ t = 0
    · rw [ht, hD.map_zero, zero_mul, zero_smul]
    · rw [(mul_eq_zero.mp (hq t)).resolve_left ht, mul_zero, zero_smul]
  have hcomb : c • (outer (ξ 0) (E (ξ 2)) + outer (ξ 2) (E (ξ 0))) -
      c • (outer (ξ 1) (E (ξ 1)) + outer (ξ 1) (E (ξ 1))) = 0 := by
    rw [← hR, ← hR, ← Finset.sum_sub_distrib, ← hsum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← sub_smul]
    congr 1
    ring
  rw [← smul_sub] at hcomb
  have hM := (smul_eq_zero.mp hcomb).resolve_left hc'
  -- column `j`: `(Eξ₂)_j ξ₀ − 2 (Eξ₁)_j ξ₁ + (Eξ₀)_j ξ₂ = 0`
  have hcol : ∀ j, E (ξ 2) j = 0 := by
    intro j
    have hlin := Fintype.linearIndependent_iff.mp hξ ![E (ξ 2) j, -(2 * E (ξ 1) j), E (ξ 0) j]
    have h0 := hlin (by
      funext i
      have h := congrFun (congrFun hM i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, outer_apply, Matrix.zero_apply] at h
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination h) 0
    simpa using h0
  have h2 : ξ 2 = 0 := hE (by rw [map_zero]; funext j; exact hcol j)
  exact hξ.ne_zero 2 h2

end Core

end Rect
end YangBounds

/-! ## Axiom check (output appears in the build log)

Expected for each: `[propext, Classical.choice, Quot.sound]`. -/

#print axioms YangBounds.Rect.identD_rect
#print axioms YangBounds.Rect.polar_return
#print axioms YangBounds.Rect.satzR_kern
