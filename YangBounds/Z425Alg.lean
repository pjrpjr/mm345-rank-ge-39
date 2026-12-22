module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.Z425
public import YangBounds.RectFamily

@[expose] public section

/-!
# Satz Z at a normalized decomposition

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: Satz Z at a normalized decomposition of `⟨4,2,5⟩`, used by `A425.lean`. Needed
for the end theorems `yang_plus_one_all`, `plus_one_bundle`, `rank_four_two_five_eq_32`
(`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425/Z425Alg.lean`. Declarations that no end theorem needs were
removed in the clean-up round; sources, plans, tasks and stage names below refer to that origin.

Source: `erkundung/chatgpt-425-geschlossene-beweisfassung.md`, §2 ((SN), all `A_t ≠ 0`) and
§6.2 (Satz Z); `erkundung/n2n/opus-bestandsaufnahme-lean-425.md`, §2.1.

This file connects `Z425.lean` to the normal form of the packages `rechteck`, `n4` and `425`:
`alg : BilinearAlgorithm K (d + 1) 2 m r` with `x₀ = e₀`,

* `a(x)_t = aform alg t x` (`aMap alg`), `b(y)_t = β_t(emb y)` (`Rect.bmap alg`), `B = b(Y)`;
* (SN) follows from (SN2) (`sn_of_SN2`, through `Rect.psi_nonsing_R`);
* all `A_t ≠ 0` follows from (SN1) (`allNonzero_of_SN1`: `A_t(e₀) = α_t(e_{0,0}) ≠ 0`).

No genericity, no infinite field and no `QuadPolar` is needed: Satz Z holds at every normal form
with (SN1) and (SN2), over every field.

## Main results

* `satzZ425_alg`: Satz Z for `⟨4,2,5⟩` at a normal form: `dim M ≤ 3`; used by `A425.lean`.

The general forms `satzZ_alg`, `satzZ_alg_B` and the forms `satzZ425_alg_B`,
`satzZ425_alg_trace` of the origin were removed in the clean-up round.
-/

namespace SatzZ425

open Module YangBounds YangN4Haupt Rect

universe u

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- `a(x) = (a_t(x))_t` at the normal form. -/
def aMap : (Fin (d + 1) → K) →ₗ[K] (Fin r → K) := LinearMap.pi fun t => aform alg t

theorem aMap_apply (x : Fin (d + 1) → K) (t : Fin r) : aMap alg x t = aform alg t x := rfl

/-- (SN) at the normal form, from (SN2). -/
theorem sn_of_SN2 (h2 : SN2 alg) : SN (aMap alg) (bmap alg) := by
  intro x y hxy
  by_cases hy : y = 0
  · exact Or.inr hy
  · refine Or.inl (psi_nonsing_R alg h2 x y hy fun t => ?_)
    have := congrFun hxy t
    rwa [Pi.mul_apply, aMap_apply, bmap_apply, Pi.zero_apply] at this

/-- All coordinate forms `A_t` are nonzero, from (SN1): `A_t(e₀) = α_t(e_{0,0})`. -/
theorem allNonzero_of_SN1 (h1 : SN1 alg) : AllNonzero (aMap alg) := by
  classical
  intro t
  refine ⟨Pi.single 0 1, ?_⟩
  rw [aMap_apply, aform_apply, Finset.sum_eq_single 0]
  · simpa [avecsR] using h1 t
  · intro j _ hj
    simp [hj]
  · simp

/-! ## `⟨4,2,5⟩` -/

section N425

variable (alg : BilinearAlgorithm K 4 2 5 r)

/-- **Satz Z for `⟨4,2,5⟩`** at a normal form with (SN1), (SN2): a multiplier space `M` with
`μ ⊙ a(x) ∈ b(Y) + Kϑ` for all `μ ∈ M`, `x ∈ X` has `dim M ≤ 3`. -/
theorem satzZ425_alg (h1 : SN1 alg) (h2 : SN2 alg) (M : Submodule K (Fin r → K))
    (ϑ : Fin r → K) (hM : ∀ μ ∈ M, ∀ x, μ * aMap alg x ∈ LinearMap.range (bmap alg) ⊔ K ∙ ϑ) :
    finrank K M ≤ 3 :=
  satzZ425 (aMap alg) (bmap alg) (sn_of_SN2 alg h2) (allNonzero_of_SN1 alg h1) M ϑ hM

end N425

end SatzZ425

#print axioms SatzZ425.sn_of_SN2
#print axioms SatzZ425.allNonzero_of_SN1
#print axioms SatzZ425.satzZ425_alg
