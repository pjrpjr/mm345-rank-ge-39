module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.YangN4Haupt

@[expose] public section

/-!
# The chain lemma: a tight pair of embeddings forces an independent chain of length three

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the chain lemma, used by `RectFamily.lean`. Needed for the end theorems
`yang_plus_one_all`, `plus_one_bundle` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-rechteck/RectChain.lean` (stage 1 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Source: the proof proposal `erkundung/n2n/chatgpt-rechteck-dreierkette.md`, §3.3 (“Aus dem
engen Paar folgt eine unabhängige Dreierkette”) and the quadric relation (13).

Pure linear algebra over an arbitrary field `F`; nothing about matrix multiplication.

## Main results

* `exists_chain`: two linear maps `E₀, E₁ : X → Y`, `E₀` injective, with
  `dim (E₀ X + E₁ X) ≤ dim X + 1` and `dim X ≥ 3`, admit `ξ₀ ≠ 0, ξ₁, ξ₂` with
  `E₁ ξ₀ = E₀ ξ₁` and `E₁ ξ₁ = E₀ ξ₂`.
* `chain_linearIndependent`: in coordinates `c_t = a_t(·)` with weights `l₀, l₁`, the chain
  relations `l₁ ⊙ a(ξ₀) = l₀ ⊙ a(ξ₁)`, `l₁ ⊙ a(ξ₁) = l₀ ⊙ a(ξ₂)` together with the
  eigenvector exclusion (12) make `ξ₀, ξ₁, ξ₂` linearly independent.
* `chain_quadric`: the same relations give `l₀ (c₀ c₂ − c₁²) = 0` coordinatewise (13).

## Deviations from the prose

1. **Existence by one dimension count.** The prose takes `𝒞₂ ⊆ 𝒞₁ ⊆ 𝒞` with codimension at most
   one each. Here the kernel of `(x₀, x₁, x₂) ↦ (E₁x₀ − E₀x₁, E₁x₁ − E₀x₂)` is used: its image
   lies in `S × S` with `S = E₀X + E₁X`, so its kernel has dimension at least
   `3n − 2(n+1) = n − 2 ≥ 1`, and `x₀ = 0` forces `x = 0` because `E₀` is injective.
2. **No spectral projections and no generic choice of `y₀`.** The prose restricts to the joint
   support `S_*` (choosing `y₀` with full support there) and uses that a diagonal operator has an
   eigenvector in each nonzero invariant subspace. Here a dependence `ξ₂ = α ξ₀ + β ξ₁` gives
   `c₀ (l₁² − β l₀ l₁ − α l₀²) = 0` in every coordinate; if `x² − βx − α` has a root `κ` in `F`,
   the vector `ξ₁ − (β − κ) ξ₀` is an eigenvector for `κ`, otherwise `l₀ ⊙ a(ξ₀) = 0`.
   Coordinates with `l₀ = 0` need no special care: there the chain relations already give
   `l₁ c₀ = l₁ c₁ = 0`.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace Rect

open Module

universe u v w

section Chain

variable {F : Type u} [Field F] {X : Type v} {Y : Type w} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

/-- **Existence of a chain** (prose §3.3, first part). -/
theorem exists_chain [FiniteDimensional F X] (E₀ E₁ : X →ₗ[F] Y) (hE₀ : Function.Injective E₀)
    (hdim : finrank F (LinearMap.range E₀ ⊔ LinearMap.range E₁ : Submodule F Y) ≤
      finrank F X + 1)
    (hX : 3 ≤ finrank F X) :
    ∃ ξ₀ ξ₁ ξ₂ : X, ξ₀ ≠ 0 ∧ E₁ ξ₀ = E₀ ξ₁ ∧ E₁ ξ₁ = E₀ ξ₂ := by
  classical
  set S : Submodule F Y := LinearMap.range E₀ ⊔ LinearMap.range E₁ with hS
  let p₀ : (X × X) × X →ₗ[F] X := LinearMap.fst F X X ∘ₗ LinearMap.fst F (X × X) X
  let p₁ : (X × X) × X →ₗ[F] X := LinearMap.snd F X X ∘ₗ LinearMap.fst F (X × X) X
  let p₂ : (X × X) × X →ₗ[F] X := LinearMap.snd F (X × X) X
  let Φ : (X × X) × X →ₗ[F] Y × Y :=
    LinearMap.prod (E₁ ∘ₗ p₀ - E₀ ∘ₗ p₁) (E₁ ∘ₗ p₁ - E₀ ∘ₗ p₂)
  have hΦ : ∀ x : (X × X) × X, Φ x = (E₁ x.1.1 - E₀ x.1.2, E₁ x.1.2 - E₀ x.2) := fun _ => rfl
  have hmem : ∀ a b : X, E₁ a - E₀ b ∈ S := fun a b =>
    sub_mem (Submodule.mem_sup_right ⟨a, rfl⟩) (Submodule.mem_sup_left ⟨b, rfl⟩)
  -- the image of `Φ` lies in `S × S`
  let ι : S × S →ₗ[F] Y × Y := LinearMap.prodMap S.subtype S.subtype
  have hrange : LinearMap.range Φ ≤ LinearMap.range ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(⟨_, hmem x.1.1 x.1.2⟩, ⟨_, hmem x.1.2 x.2⟩), by rw [hΦ]; rfl⟩
  have hι : finrank F (LinearMap.range ι) ≤ 2 * (finrank F X + 1) := by
    refine (LinearMap.finrank_range_le ι).trans ?_
    rw [Module.finrank_prod]
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [Module.finrank_prod, Module.finrank_prod] at hrn
  have hker : LinearMap.ker Φ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hrn
    have := Submodule.finrank_mono hrange
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, hΦ, Prod.mk_eq_zero, sub_eq_zero, sub_eq_zero] at hx
  refine ⟨x.1.1, x.1.2, x.2, fun h0 => hx0 ?_, hx.1, hx.2⟩
  have h1 : x.1.2 = 0 := hE₀ (by rw [← hx.1, h0, map_zero, map_zero])
  have h2 : x.2 = 0 := hE₀ (by rw [← hx.2, h1, map_zero, map_zero])
  exact Prod.ext (Prod.ext h0 h1) h2

variable {ι : Type*} (a : ι → (X →ₗ[F] F)) (l₀ l₁ : ι → F)

/-- A chain cannot collapse to `ξ₁ = κ ξ₀`: that would make `ξ₀` an eigenvector (prose (12)). -/
theorem chain_pair_false
    (h₁ : ∀ (κ : F) (u : X), (∀ t, (l₁ t - κ * l₀ t) * a t u = 0) → u = 0)
    {ξ₀ ξ₁ : X} (hξ₀ : ξ₀ ≠ 0) (r₁ : ∀ t, l₁ t * a t ξ₀ = l₀ t * a t ξ₁) (κ : F)
    (hκ : ξ₁ = κ • ξ₀) : False := by
  apply hξ₀
  apply h₁ κ
  intro t
  have h := r₁ t
  rw [hκ, map_smul, smul_eq_mul] at h
  linear_combination h

/-- **The chain is independent** (prose §3.3, second part). `h₀` says that `l₀ ⊙ a(·)` is
injective, `h₁` excludes eigenvectors (prose (12)). -/
theorem chain_linearIndependent
    (h₀ : ∀ u : X, (∀ t, l₀ t * a t u = 0) → u = 0)
    (h₁ : ∀ (κ : F) (u : X), (∀ t, (l₁ t - κ * l₀ t) * a t u = 0) → u = 0)
    {ξ₀ ξ₁ ξ₂ : X} (hξ₀ : ξ₀ ≠ 0) (r₁ : ∀ t, l₁ t * a t ξ₀ = l₀ t * a t ξ₁)
    (r₂ : ∀ t, l₁ t * a t ξ₁ = l₀ t * a t ξ₂) :
    LinearIndependent F ![ξ₀, ξ₁, ξ₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
  have hc : ∀ t, g 0 * a t ξ₀ + g 1 * a t ξ₁ + g 2 * a t ξ₂ = 0 := by
    intro t
    have h := congrArg (a t) hg
    simpa only [map_add, map_smul, smul_eq_mul, map_zero] using h
  by_cases g2 : g 2 = 0
  · by_cases g1 : g 1 = 0
    · have h : g 0 • ξ₀ = 0 := by simpa [g1, g2] using hg
      have g0 : g 0 = 0 := (smul_eq_zero.mp h).resolve_right hξ₀
      intro i
      fin_cases i
      · exact g0
      · exact g1
      · exact g2
    · exfalso
      refine chain_pair_false a l₀ l₁ h₁ hξ₀ r₁ (-(g 0) / g 1) ?_
      rw [g2, zero_smul, add_zero] at hg
      have h : g 1 • ξ₁ = -(g 0 • ξ₀) := eq_neg_of_add_eq_zero_right hg
      calc ξ₁ = (g 1)⁻¹ • (g 1 • ξ₁) := by rw [smul_smul, inv_mul_cancel₀ g1, one_smul]
        _ = (-(g 0) / g 1) • ξ₀ := by
          rw [h, smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul, neg_mul_eq_mul_neg]
  · exfalso
    set α : F := -(g 0) / g 2 with hα
    set β : F := -(g 1) / g 2 with hβ
    have hc2 : ∀ t, a t ξ₂ = α * a t ξ₀ + β * a t ξ₁ := by
      intro t
      rw [hα, hβ]
      field_simp
      linear_combination hc t
    -- `c₀ (l₁² − β l₀ l₁ − α l₀²) = 0` in every coordinate
    have hstar : ∀ t, a t ξ₀ * (l₁ t ^ 2 - β * l₀ t * l₁ t - α * l₀ t ^ 2) = 0 := by
      intro t
      linear_combination (l₁ t - β * l₀ t) * r₁ t + l₀ t * r₂ t + l₀ t ^ 2 * hc2 t
    by_cases hroot : ∃ κ : F, κ ^ 2 - β * κ - α = 0
    · obtain ⟨κ, hκ⟩ := hroot
      -- `w = ξ₁ − (β − κ) ξ₀` is an eigenvector for `κ`, hence zero
      have hw : ξ₁ - (β - κ) • ξ₀ = 0 := by
        apply h₁ κ
        intro t
        rw [map_sub, map_smul, smul_eq_mul]
        by_cases hl : l₀ t = 0
        · have e1 := r₁ t
          have e2 := r₂ t
          rw [hl] at e1 e2 ⊢
          linear_combination e2 - (β - κ) * e1
        · have h : l₀ t * ((l₁ t - κ * l₀ t) * (a t ξ₁ - (β - κ) * a t ξ₀)) = 0 := by
            linear_combination hstar t - a t ξ₀ * l₀ t ^ 2 * hκ - (l₁ t - κ * l₀ t) * r₁ t
          exact (mul_eq_zero.mp h).resolve_left hl
      exact chain_pair_false a l₀ l₁ h₁ hξ₀ r₁ (β - κ) (sub_eq_zero.mp hw)
    · push Not at hroot
      apply hξ₀
      apply h₀
      intro t
      by_cases hl : l₀ t = 0
      · rw [hl, zero_mul]
      · have hne : l₁ t ^ 2 - β * l₀ t * l₁ t - α * l₀ t ^ 2 ≠ 0 := by
          intro h
          apply hroot (l₁ t / l₀ t)
          field_simp
          linear_combination h
        rw [(mul_eq_zero.mp (hstar t)).resolve_right hne, mul_zero]

end Chain

/-- **The quadric relation** (prose (13)) in one coordinate: from `l₁ c₀ = l₀ c₁` and
`l₁ c₁ = l₀ c₂` follows `l₀ (c₀ c₂ − c₁²) = 0`. -/
theorem chain_quadric {F : Type u} [Field F] (l₀ l₁ c₀ c₁ c₂ : F) (r₁ : l₁ * c₀ = l₀ * c₁)
    (r₂ : l₁ * c₁ = l₀ * c₂) : l₀ * (c₀ * c₂ - c₁ ^ 2) = 0 := by
  have h : l₀ * (l₀ * (c₀ * c₂ - c₁ ^ 2)) = 0 := by
    linear_combination (-(l₀ * c₀)) * r₂ + (l₀ * c₁) * r₁
  rcases mul_eq_zero.mp h with h | h
  · rw [h, zero_mul]
  · exact h

end Rect
end YangBounds

/-! ## Axiom check (output appears in the build log)

Expected for each: `[propext, Classical.choice, Quot.sound]`. -/

#print axioms YangBounds.Rect.exists_chain
#print axioms YangBounds.Rect.chain_pair_false
#print axioms YangBounds.Rect.chain_linearIndependent
#print axioms YangBounds.Rect.chain_quadric
