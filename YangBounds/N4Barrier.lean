module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.N4Quadric

@[expose] public section

/-!
# `⟨4,2,m⟩`: the two-kernel barrier (I1) and the multi-kernel bound (P_s)

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the two-kernel barrier and the multi-kernel bound for `⟨4,2,m⟩`; also used by
`PlusOneBarrier.lean`. Needed for the end theorems `yang_plus_one_all`, `stapleton_plus_one_all`,
`plus_one_bundle`, `rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-n4/N4Barrier.lean` (stage 1 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Source: the proof proposal `erkundung/n2n/chatgpt-n4-beweisfassung.md`, §3.1 (the return maps
`E_y`, (S_y)) and §3.4 ((I1), (P7), (P_s), (K5)).

## Notation (as in `paket-rechteck/RectFamily.lean`)

* `X = K^n`, `n = d + 1`, `Y = K^m`; `a_t(x) = aform alg t x`, `b_t(y) = β_t(emb y)`;
* the prose's `x₀` is the basis vector `e₀`, so `u_t = a_t(x₀) = avecsR alg t 0`;
* `D = commonKer alg`, the common kernel of `F_1, …, F_d` (`Fq`);
* `IsFamily alg y E`: `a_{t,0} b_t(E x) = a_t(x) b_t(y)` for all `x, t` (prose (S_y));
* `psiU alg x y = a(x) ⊘ u ⊙ b(y)`, and `prodSpan alg D = 𝒜 ⊙ b(D)`, the span of all
  `psiU alg x y` with `y ∈ D`.

## Main results

All results hold for arbitrary `n = d + 1`; for `n = 4` the bounds are the prose's numbers.

* `two_kernel_barrier` (prose (I1)): for independent `y', y''` with return maps `E', E''`,
  `dim (E'(X) ∩ E''(X)) ≤ 1`.
* `finrank_prodSpan_ge_of_pair` (prose (P7)): if `D ∋ y', y''` independent, then
  `dim (𝒜 ⊙ b(D)) ≥ 2n − 1`; `finrank_prodSpan_pair` gives the prose's equality
  `dim (𝒜 ⊙ b(D')) = dim (E'(X) + E''(X))` for `D' = span {y', y''}`.
* `multi_kernel_bound` (prose (P_s)): for `D' ≤ D` with `s = dim D' ≥ 2`,
  `dim (𝒜 ⊙ b(D')) ≥ s + 2n − 3`.
* `kernel_bound` (prose (K5)): `s = dim D ≥ 2` implies `s ≤ m − (2n − 3)`.
* `n4_multi_kernel_bound`, `n4_kernel_bound`: the case `n = 4` at
  the generic point of an arbitrary decomposition over an arbitrary field `K`, with the
  prose's numbers `s + 5` and `s ≤ m − 5`.

## Deviations from the prose

1. **(I1) without the symmetric algebra.** The prose concludes `a₁'a₂'' − a₂'a₁'' = 0` in
   `Sym X` from (QS) and uses that `Sym X` is factorial. Here (QS) is used in its polar form
   (`QuadPolar`, `quad_vanish`), and the proportionality `a_i'' = λ a_i'` is read off by
   evaluating at two dual vectors (`proportional_of_polar`). No factoriality is needed.
2. **(P_s) by a modular dimension count.** The prose projects `V_D` onto `s − 2` coordinates.
   Here the same coordinates `Z` (from `exists_coords`) are used, and the bound comes from
   `dim b(D) + dim (V_D ∩ C) ≤ dim V_D + dim (b(D) ∩ C)` with `C` the coordinate subspace; this
   is the surjectivity of the projection on `V_D` in dimension form.
3. **(P_s) for every subspace of the common kernel**, not only for `D` itself; (K5) is stated
   for `D`.
4. **Generic point instead of `K(z)`**, as in the square and rectangle packages; the prose's
   `D`, `E_y`, `𝒜`, `b` are those of the generic normal form `genAlgR alg`.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace N4

open Module YangN4Haupt Matrix Rect Square

universe u

/-! ## Two dual vectors and proportionality -/

section Proportional

variable {K : Type u} [Field K] {n : ℕ}

/-- For independent `x₁, x₂` there is a linear form `f` with `f x₁ = 1`, `f x₂ = 0`. -/
theorem exists_dual_one_zero {x₁ x₂ : Fin n → K} (h : LinearIndependent K ![x₁, x₂]) :
    ∃ f : Module.Dual K (Fin n → K), f x₁ = 1 ∧ f x₂ = 0 := by
  classical
  have hx : x₁ ∉ K ∙ x₂ := by
    intro hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have := (LinearIndependent.pair_iff.mp h) 1 (-c) (by rw [one_smul, neg_smul, ← hc, add_neg_cancel])
    exact one_ne_zero this.1
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx
    (Module.Projective.of_free (R := K) (P := (Fin n → K) ⧸ (K ∙ x₂)))
  refine ⟨(f x₁)⁻¹ • f, ?_, ?_⟩
  · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf1]
  · have : f x₂ ∈ (K ∙ x₂).map f := ⟨x₂, Submodule.mem_span_singleton_self x₂, rfl⟩
    rw [hf2, Submodule.mem_bot] at this
    rw [LinearMap.smul_apply, this, smul_zero]

/-- **Proportionality from the polar identities** (replaces the factoriality step of (I1)):
if `x₁, x₂` are independent and the quadric `x₁ z₂ − x₂ z₁` has vanishing polar vector and
vanishes on every linear form, then `z₁ = λ x₁` and `z₂ = λ x₂`. -/
theorem proportional_of_polar {x₁ x₂ z₁ z₂ : Fin n → K} (hx : LinearIndependent K ![x₁, x₂])
    (hP : ∀ f : Module.Dual K (Fin n → K), f x₁ • z₂ + f z₂ • x₁ = f x₂ • z₁ + f z₁ • x₂)
    (hq : ∀ f : Module.Dual K (Fin n → K), f x₁ * f z₂ = f x₂ * f z₁) :
    ∃ c : K, z₁ = c • x₁ ∧ z₂ = c • x₂ := by
  obtain ⟨f, hf1, hf2⟩ := exists_dual_one_zero hx
  have hx' : LinearIndependent K ![x₂, x₁] :=
    (LinearIndependent.pair_symm_iff (R := K) (x := x₁) (y := x₂)).mp hx
  obtain ⟨g, hg2, hg1⟩ := exists_dual_one_zero hx'
  -- `f`: `z₂ = f(z₁) x₂`; `g`: `z₁ = g(z₂) x₁`
  have hfz : f z₂ = 0 := by have := hq f; rw [hf1, hf2] at this; linear_combination this
  have hgz : g z₁ = 0 := by have := hq g; rw [hg1, hg2] at this; linear_combination -this
  have hz₂ : z₂ = f z₁ • x₂ := by
    have := hP f
    rw [hf1, hf2, hfz, one_smul, zero_smul, zero_smul, add_zero, zero_add] at this
    exact this
  have hz₁ : z₁ = g z₂ • x₁ := by
    have := hP g
    rw [hg1, hg2, hgz, one_smul, zero_smul, zero_smul, add_zero, zero_add] at this
    exact this.symm
  -- `f + g` takes the value `1` on both: `f(z₁) = g(z₂)`
  have hc : f z₁ = g z₂ := by
    have h := hq (f + g)
    simp only [LinearMap.add_apply, hf1, hf2, hg1, hg2, hfz, hgz] at h
    linear_combination -h
  refine ⟨g z₂, hz₁, ?_⟩
  rw [← hc]
  exact hz₂

end Proportional

/-! ## The return maps, the product span and the common kernel -/

section Family

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- **The return map** `E_y` (prose (S_y)): `a_{t,0} b_t(E x) = a_t(x) b_t(y)` for all `x, t`. -/
def IsFamily (y : Fin m → K) (E : (Fin (d + 1) → K) →ₗ[K] (Fin m → K)) : Prop :=
  ∀ x t, avecsR alg t 0 * alg.beta t (emb (E x)) = aform alg t x * alg.beta t (emb y)

/-- The common kernel `D` of `F_1, …, F_d`. -/
def commonKer : Submodule K (Fin m → K) := ⨅ i, LinearMap.ker (Fq alg i)

theorem mem_commonKer {y : Fin m → K} : y ∈ commonKer alg ↔ ∀ i, Fq alg i y = 0 := by
  simp [commonKer, Submodule.mem_iInf]

/-- Every `y ∈ D` has a return map (prose §3.1, from `Rect.exists_family`). -/
theorem exists_isFamily {y : Fin m → K} (hy : y ∈ commonKer alg) :
    ∃ E, IsFamily alg y E :=
  exists_family alg y ((mem_commonKer alg).mp hy)

/-- `E_y` is injective for `y ≠ 0`. -/
theorem isFamily_injective (h2 : SN2 alg) {y : Fin m → K} (hy : y ≠ 0)
    {E : (Fin (d + 1) → K) →ₗ[K] (Fin m → K)} (hE : IsFamily alg y E) : Function.Injective E :=
  family_injective alg h2 hy E hE

/-- (S_y) with `μ_t = b_t(y) / a_{t,0}`: `b_t(E x) = μ_t a_t(x)`. -/
theorem isFamily_mu (h1 : SN1 alg) {y : Fin m → K}
    {E : (Fin (d + 1) → K) →ₗ[K] (Fin m → K)} (hE : IsFamily alg y E) (t : Fin r)
    (x : Fin (d + 1) → K) :
    alg.beta t (emb (E x)) = alg.beta t (emb y) / avecsR alg t 0 * aform alg t x := by
  have ha : avecsR alg t 0 ≠ 0 := h1 t
  have h := hE x t
  field_simp
  linear_combination h

/-- `a(x) ⊘ u ⊙ b(y)`. -/
def psiU (x : Fin (d + 1) → K) (y : Fin m → K) : Fin r → K :=
  fun t => aform alg t x * alg.beta t (emb y) / avecsR alg t 0

/-- `𝒜 ⊙ b(D)`: the span of all `a(x) ⊘ u ⊙ b(y)` with `y ∈ D`. -/
def prodSpan (D : Submodule K (Fin m → K)) : Submodule K (Fin r → K) :=
  Submodule.span K {w | ∃ x, ∃ y ∈ D, psiU alg x y = w}

theorem psiU_mem_prodSpan {D : Submodule K (Fin m → K)} (x : Fin (d + 1) → K) {y : Fin m → K}
    (hy : y ∈ D) : psiU alg x y ∈ prodSpan alg D :=
  Submodule.subset_span ⟨x, y, hy, rfl⟩

theorem prodSpan_mono {D D' : Submodule K (Fin m → K)} (h : D ≤ D') :
    prodSpan alg D ≤ prodSpan alg D' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨x, y, hy, rfl⟩
  exact ⟨x, y, h hy, rfl⟩

/-- `b(E_y x) = a(x) ⊘ u ⊙ b(y)`. -/
theorem bmap_family (h1 : SN1 alg) {y : Fin m → K}
    {E : (Fin (d + 1) → K) →ₗ[K] (Fin m → K)} (hE : IsFamily alg y E) (x : Fin (d + 1) → K) :
    bmap alg (E x) = psiU alg x y := by
  funext t
  rw [bmap_apply, isFamily_mu alg h1 hE, psiU]
  ring

/-- `1 ∈ 𝒜`: `b(D) ⊆ 𝒜 ⊙ b(D)`. -/
theorem map_bmap_le_prodSpan (h1 : SN1 alg) (D : Submodule K (Fin m → K)) :
    D.map (bmap alg) ≤ prodSpan alg D := by
  rintro _ ⟨y, hy, rfl⟩
  have he : psiU alg (Pi.single 0 1) y = bmap alg y := by
    funext t
    have ha : avecsR alg t 0 ≠ 0 := h1 t
    have hae : aform alg t (Pi.single 0 1) = avecsR alg t 0 := by
      rw [aform_apply, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rw [psiU, hae, bmap_apply]
    field_simp
  rw [← he]
  exact psiU_mem_prodSpan alg _ hy

/-- On `D ∩ Y_Z` the products vanish on the coordinates `Z`. -/
theorem prodSpan_le_coordZero {D : Submodule K (Fin m → K)} {Z : Finset (Fin r)}
    (h : D ≤ ySub alg Z) : prodSpan alg D ≤ coordZero Z := by
  rw [prodSpan, Submodule.span_le]
  rintro _ ⟨x, y, hy, rfl⟩ t ht
  simp only [psiU, (mem_ySub alg).mp (h hy) t ht, mul_zero, zero_div]

/-- `𝒜 ⊙ b(D) ⊆ ℬ` for `D` inside the common kernel. -/
theorem prodSpan_le_range_bmap (h1 : SN1 alg) {D : Submodule K (Fin m → K)}
    (hD : D ≤ commonKer alg) : prodSpan alg D ≤ LinearMap.range (bmap alg) := by
  rw [prodSpan, Submodule.span_le]
  rintro _ ⟨x, y, hy, rfl⟩
  obtain ⟨E, hE⟩ := exists_isFamily alg (hD hy)
  exact ⟨E x, bmap_family alg h1 hE x⟩

end Family

/-! ## The two-kernel barrier (I1) -/

section Barrier

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- Two independent vectors in a subspace of dimension at least two. -/
theorem exists_pair_of_two_le_finrank {V : Type*} [AddCommGroup V] [Module K V]
    (N : Submodule K V) [FiniteDimensional K N] (h : 2 ≤ finrank K N) :
    ∃ y₀ ∈ N, ∃ y₁ ∈ N, LinearIndependent K ![y₀, y₁] := by
  have : Nontrivial N := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : N)
  obtain ⟨y₁, h⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := K) (by omega) hy₀
  refine ⟨y₀, y₀.2, y₁, y₁.2, ?_⟩
  have := h.map' N.subtype (Submodule.ker_subtype N)
  convert this using 1
  funext i
  fin_cases i <;> rfl

/-- **The two-kernel barrier (I1)** (prose §3.4): for independent `y', y''` with return maps
`E', E''`, the images meet in dimension at most one. -/
theorem two_kernel_barrier (h1 : SN1 alg) (h2 : SN2 alg) (hQ : QuadPolar alg)
    {y' y'' : Fin m → K} (hy : LinearIndependent K ![y', y''])
    {E' E'' : (Fin (d + 1) → K) →ₗ[K] (Fin m → K)} (hE' : IsFamily alg y' E')
    (hE'' : IsFamily alg y'' E'') :
    finrank K (LinearMap.range E' ⊓ LinearMap.range E'' : Submodule K (Fin m → K)) ≤ 1 := by
  classical
  by_contra hlt
  push Not at hlt
  set V := (LinearMap.range E' ⊓ LinearMap.range E'' : Submodule K (Fin m → K)) with hV
  -- two independent vectors `w₁, w₂` in the intersection
  obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ := exists_pair_of_two_le_finrank V (by omega)
  obtain ⟨x₁, rfl⟩ := hw₁.1
  obtain ⟨x₂, rfl⟩ := hw₂.1
  obtain ⟨z₁, hz₁⟩ := hw₁.2
  obtain ⟨z₂, hz₂⟩ := hw₂.2
  have hy'0 : y' ≠ 0 := hy.ne_zero 0
  have hinj' := isFamily_injective alg h2 hy'0 hE'
  -- `x₁, x₂` are independent
  have hx : LinearIndependent K ![x₁, x₂] := by
    refine LinearIndependent.of_comp E' ?_
    convert hw using 1
    funext i
    fin_cases i <;> rfl
  -- coordinates: `a_t(x_i) b_t(y') = a_t(z_i) b_t(y'')`
  have coord : ∀ (x z : Fin (d + 1) → K), E'' z = E' x →
      ∀ t, aform alg t x * alg.beta t (emb y') = aform alg t z * alg.beta t (emb y'') := by
    intro x z h t
    rw [← hE' x t, ← hE'' z t, h]
  have c₁ := coord x₁ z₁ hz₁
  have c₂ := coord x₂ z₂ hz₂
  -- the quadric `x₁ z₂ − x₂ z₁` with weight `μ' = b(y') ⊘ u`
  set μ : Fin r → K := fun t => alg.beta t (emb y') / avecsR alg t 0 with hμ
  have hS : ∀ t x, alg.beta t (emb (E' x)) = μ t * aform alg t x :=
    fun t x => isFamily_mu alg h1 hE' t x
  have hq : ∀ t, μ t * ∑ j, aform alg t (![x₁, x₂] j) * aform alg t (![z₂, -z₁] j) = 0 := by
    intro t
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg]
    rw [hμ, div_mul_eq_mul_div, div_eq_zero_iff]
    left
    linear_combination aform alg t z₂ * c₁ t - aform alg t z₁ * c₂ t
  have hP := hQ E' μ hinj' hS (Fin 2) ![x₁, x₂] ![z₂, -z₁] hq
  have hq0 := quad_vanish alg hQ E' μ hinj' hS ![x₁, x₂] ![z₂, -z₁] hq
  obtain ⟨c, hcz₁, -⟩ := proportional_of_polar (z₁ := z₁) (z₂ := z₂) hx
    (fun f => by
      have h := hP f
      rw [Fin.sum_univ_two] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, smul_neg, neg_smul] at h
      linear_combination (norm := module) h)
    (fun f => by
      have h := hq0 f
      rw [Fin.sum_univ_two] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg] at h
      linear_combination h)
  -- then `a(x₁) ⊙ b(y' − c y'') = 0`, so `x₁ = 0` by (SN)
  have hyc : y' - c • y'' ≠ 0 := by
    intro h0
    have := (LinearIndependent.pair_iff.mp hy) 1 (-c)
      (by rw [one_smul, neg_smul, ← sub_eq_add_neg]; exact h0)
    exact one_ne_zero this.1
  have hx₁ : x₁ = 0 := by
    refine psi_nonsing_R alg h2 x₁ (y' - c • y'') hyc fun t => ?_
    have h := c₁ t
    rw [hcz₁, map_smul, smul_eq_mul] at h
    rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul]
    linear_combination h
  exact hx.ne_zero 0 (by simpa using hx₁)

end Barrier

/-! ## (P7), (P_s) and (K5) -/

section Bounds

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- `dim (E'(X) + E''(X)) ≥ 2n − 1`, from (I1). -/
theorem finrank_sup_ranges_ge (h1 : SN1 alg) (h2 : SN2 alg) (hQ : QuadPolar alg)
    {y' y'' : Fin m → K} (hy : LinearIndependent K ![y', y''])
    {E' E'' : (Fin (d + 1) → K) →ₗ[K] (Fin m → K)} (hE' : IsFamily alg y' E')
    (hE'' : IsFamily alg y'' E'') :
    2 * d + 1 ≤
      finrank K (LinearMap.range E' ⊔ LinearMap.range E'' : Submodule K (Fin m → K)) := by
  have hb := two_kernel_barrier alg h1 h2 hQ hy hE' hE''
  have hy'0 : y' ≠ 0 := by simpa using hy.ne_zero 0
  have hy''0 : y'' ≠ 0 := by simpa using hy.ne_zero 1
  have hr' : finrank K (LinearMap.range E') = d + 1 := by
    rw [LinearMap.finrank_range_of_inj (isFamily_injective alg h2 hy'0 hE'),
      Module.finrank_fin_fun]
  have hr'' : finrank K (LinearMap.range E'') = d + 1 := by
    rw [LinearMap.finrank_range_of_inj (isFamily_injective alg h2 hy''0 hE''),
      Module.finrank_fin_fun]
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range E') (LinearMap.range E'')
  omega

/-- `b(E'(X) + E''(X)) ⊆ 𝒜 ⊙ b(D)` for `y', y'' ∈ D`. -/
theorem map_sup_ranges_le_prodSpan (h1 : SN1 alg) {D : Submodule K (Fin m → K)}
    {y' y'' : Fin m → K} (hy' : y' ∈ D) (hy'' : y'' ∈ D)
    {E' E'' : (Fin (d + 1) → K) →ₗ[K] (Fin m → K)} (hE' : IsFamily alg y' E')
    (hE'' : IsFamily alg y'' E'') :
    (LinearMap.range E' ⊔ LinearMap.range E'').map (bmap alg) ≤ prodSpan alg D := by
  rw [Submodule.map_sup, sup_le_iff]
  constructor
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [bmap_family alg h1 hE']
    exact psiU_mem_prodSpan alg x hy'
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [bmap_family alg h1 hE'']
    exact psiU_mem_prodSpan alg x hy''

/-- **(P7)** (prose §3.4): if `D` contains independent `y', y''` and lies in the common kernel,
then `dim (𝒜 ⊙ b(D)) ≥ 2n − 1` (`= 7` for `n = 4`). -/
theorem finrank_prodSpan_ge_of_pair (h1 : SN1 alg) (h2 : SN2 alg) (hQ : QuadPolar alg)
    {D : Submodule K (Fin m → K)} (hD : D ≤ commonKer alg) {y' y'' : Fin m → K}
    (hy' : y' ∈ D) (hy'' : y'' ∈ D) (hy : LinearIndependent K ![y', y'']) :
    2 * d + 1 ≤ finrank K (prodSpan alg D) := by
  obtain ⟨E', hE'⟩ := exists_isFamily alg (hD hy')
  obtain ⟨E'', hE''⟩ := exists_isFamily alg (hD hy'')
  have hle := Submodule.finrank_mono (map_sup_ranges_le_prodSpan alg h1 hy' hy'' hE' hE'')
  have heq : finrank K ((LinearMap.range E' ⊔ LinearMap.range E'').map (bmap alg)) =
      finrank K (LinearMap.range E' ⊔ LinearMap.range E'' : Submodule K (Fin m → K)) :=
    ((Submodule.equivMapOfInjective _ (bmap_injective alg) _).finrank_eq).symm
  have := finrank_sup_ranges_ge alg h1 h2 hQ hy hE' hE''
  omega

/-- **The multi-kernel bound (P_s)** (prose §3.4): for a subspace `D` of the common kernel with
`s = dim D ≥ 2`, `dim (𝒜 ⊙ b(D)) ≥ s + 2n − 3` (`= s + 5` for `n = 4`). -/
theorem multi_kernel_bound (h1 : SN1 alg) (h2 : SN2 alg) (hQ : QuadPolar alg)
    {D : Submodule K (Fin m → K)} (hD : D ≤ commonKer alg) (hs : 2 ≤ finrank K D) :
    finrank K D + 2 * d ≤ finrank K (prodSpan alg D) + 1 := by
  classical
  set s := finrank K D with hsdef
  -- `b(D)` and `s − 2` coordinates on which it projects onto `F^{s−2}`
  set A : Submodule K (Fin r → K) := D.map (bmap alg) with hA
  have hAdim : finrank K A = s :=
    ((Submodule.equivMapOfInjective _ (bmap_injective alg) D).finrank_eq).symm
  obtain ⟨Z, hZc, hZ⟩ := exists_coords A (s - 2) (by omega)
  -- `D' = D ∩ Y_Z` has dimension at least two
  have hD'2 : 2 ≤ finrank K (D ⊓ ySub alg Z : Submodule K (Fin m → K)) := by
    have h1' := finrank_ySub_ge alg Z
    have h2' := Submodule.finrank_sup_add_finrank_inf_eq D (ySub alg Z)
    have h3 : finrank K (D ⊔ ySub alg Z : Submodule K _) ≤ m := by
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_fin_fun]
    omega
  obtain ⟨y₀, hy₀, y₁, hy₁, hind⟩ := exists_pair_of_two_le_finrank _ hD'2
  have hP7 := finrank_prodSpan_ge_of_pair alg h1 h2 hQ (le_trans inf_le_left hD) hy₀ hy₁ hind
  -- `𝒜 ⊙ b(D')` lies in `V_D` and vanishes on `Z`
  set B := prodSpan alg D with hB
  have hAB : A ≤ B := map_bmap_le_prodSpan alg h1 D
  have hD'BC : prodSpan alg (D ⊓ ySub alg Z) ≤ B ⊓ coordZero Z :=
    le_inf (prodSpan_mono alg inf_le_left) (prodSpan_le_coordZero alg inf_le_right)
  -- the modular count `dim A + dim (B ∩ C) ≤ dim B + dim (A ∩ C)`
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq A (B ⊓ coordZero Z)
  have hsup : finrank K (A ⊔ (B ⊓ coordZero Z) : Submodule K _) ≤ finrank K B :=
    Submodule.finrank_mono (sup_le hAB inf_le_left)
  have hinf : A ⊓ (B ⊓ coordZero Z) = A ⊓ coordZero Z := by
    rw [← inf_assoc, inf_eq_left.mpr hAB]
  rw [hinf] at hmod
  have := Submodule.finrank_mono hD'BC
  omega

/-- **(K5)** (prose §3.4): if the common kernel has dimension `s ≥ 2`, then
`s ≤ m − (2n − 3)` (`s ≤ m − 5` for `n = 4`), because `𝒜 ⊙ b(D) ⊆ ℬ`. -/
theorem kernel_bound (h1 : SN1 alg) (h2 : SN2 alg) (hQ : QuadPolar alg)
    (hs : 2 ≤ finrank K (commonKer alg)) : finrank K (commonKer alg) + 2 * d ≤ m + 1 := by
  have h := multi_kernel_bound alg h1 h2 hQ le_rfl hs
  have hle := Submodule.finrank_mono (prodSpan_le_range_bmap alg h1 (le_refl (commonKer alg)))
  have hr : finrank K (LinearMap.range (bmap alg)) = m := by
    rw [LinearMap.finrank_range_of_inj (bmap_injective alg), Module.finrank_fin_fun]
  omega

end Bounds

/-! ## The case `n = 4` at the generic point -/

section N4Generic

variable {K : Type u} [Field K] {m r : ℕ} (alg : BilinearAlgorithm K 4 2 m r)

/-- **(P_s) for `⟨4,2,m⟩`**: for every subspace `D` of the common kernel with `s = dim D ≥ 2`,
`dim (𝒜 ⊙ b(D)) ≥ s + 5`. -/
theorem n4_multi_kernel_bound (hα : ∀ t, alg.alpha t ≠ 0)
    {D : Submodule (GField K 3) (Fin m → GField K 3)} (hD : D ≤ commonKer (genAlgR alg))
    (hs : 2 ≤ finrank (GField K 3) D) :
    finrank (GField K 3) D + 5 ≤ finrank (GField K 3) (prodSpan (genAlgR alg) D) := by
  have := multi_kernel_bound (genAlgR alg) (genSN1R alg hα) (genSN2R alg)
    (quadPolar_genAlgR alg) hD hs
  omega

/-- **(K5) for `⟨4,2,m⟩`**: if the common kernel has dimension `s ≥ 2`, then `s ≤ m − 5`. -/
theorem n4_kernel_bound (hα : ∀ t, alg.alpha t ≠ 0)
    (hs : 2 ≤ finrank (GField K 3) (commonKer (genAlgR alg))) :
    finrank (GField K 3) (commonKer (genAlgR alg)) + 5 ≤ m := by
  have := kernel_bound (genAlgR alg) (genSN1R alg hα) (genSN2R alg) (quadPolar_genAlgR alg) hs
  omega

end N4Generic

end N4
end YangBounds

/-! ## Axiom check (output appears in the build log)

Expected for each: `[propext, Classical.choice, Quot.sound]`. -/

#print axioms YangBounds.N4.proportional_of_polar
#print axioms YangBounds.N4.exists_isFamily
#print axioms YangBounds.N4.two_kernel_barrier
#print axioms YangBounds.N4.finrank_sup_ranges_ge
#print axioms YangBounds.N4.finrank_prodSpan_ge_of_pair
#print axioms YangBounds.N4.multi_kernel_bound
#print axioms YangBounds.N4.kernel_bound
#print axioms YangBounds.N4.n4_multi_kernel_bound
#print axioms YangBounds.N4.n4_kernel_bound
