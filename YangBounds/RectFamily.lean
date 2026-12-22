module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.RectEquality
public import YangBounds.RectChain

@[expose] public section

/-!
# Rectangular formats `⟨n,2,m⟩`, `m > n ≥ 5`: the common family, its truncation and the chain

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the common family, its truncation and the chain for `⟨n,2,m⟩`; also used by
`Z425Alg.lean`. Needed for the end theorems `yang_plus_one_all`, `plus_one_bundle`,
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-rechteck/RectFamily.lean` (stage 1 there). Declarations that no
end theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below
refer to that origin.

Source: the proof proposal `erkundung/n2n/chatgpt-rechteck-dreierkette.md`, §2 (the family
`E_y`, (6), (S_y)), §3.2 (truncation to two kernel dimensions, (9)–(12)) and §3.3 (the chain
and the quadric relation (13)).

## Notation (as in `YangN4Haupt.lean`)

* `a_t(u) = ∑_i u_i α_t(e_{i,0})` is `aform alg t u`; `avecsR alg t i = α_t(e_{i,0})`;
* `b_t(y) = β_t(emb y)`, `emb y = (0; y)`; `bmap alg y = (b_t(y))_t`;
* `Ψ(u, y)_t = a_t(u) b_t(y)`; `f_i = φ alg i`, `J = J alg`, `F_i = Fq alg i`.

## Main results

* `exists_family`: for `y` in the common kernel of `F_1, …, F_d` there is a linear map
  `E_y : K^n → K^m` with `a_{t,0} b_t(E_y u) = a_t(u) b_t(y)` (prose (6), (S_y)); it is injective
  for `y ≠ 0` (`family_injective`).
* `exists_truncation`: a subspace `N` of dimension `s ≥ 2` contains a subspace `N'` of
  dimension at least two, inside `Y' = {y : b_t(y) = 0, t ∈ Z}` with `dim Y' ≤ m − s + 2`
  (prose (9)).
* `HasChain alg`: an injective `E`, scalars `μ_t` with (S) and an independent chain
  `ξ₀, ξ₁, ξ₂` with the quadric relation `μ_t (a_t(ξ₀) a_t(ξ₂) − a_t(ξ₁)²) = 0` (prose (13)).
* `hasChain_of_length`: for `n = d + 1 ≥ 5`, `m ≥ n + 1` and `r ≤ (n+2)m + n − 3`, every
  normalized decomposition has a chain.

## Deviations from the prose

1. **Weights `b_t(y₀)`, `b_t(y₁)` instead of `M = diag(b(y₁)/b(y₀))` on `S_*`.** The chain lemma
   (`RectChain.lean`) works with the products `a_t(u) b_t(y)` directly; neither the joint
   support `S_*` nor a generic `y₀` with full support on it is needed. `y₀ ≠ 0` and
   `y₁ ∉ K y₀` are any two vectors of `N'`.
2. **`dim N ≥ m − n + 1` only.** The equality `dim N = m − n + 1` of the prose is not needed:
   a larger `N` truncates the same way.
3. **The tight pair on the `Y` side.** (11) is used as `dim (E_{y₀} X + E_{y₁} X) ≤ n + 1`,
   which is the image of `𝒞 + M𝒞` under the injective `b`; both spaces lie in `Y'`.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace Rect

open Module YangN4Haupt

universe u

section Family

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- `a_t = (α_t(e_{i,0}))_i ∈ K^{d+1}`. -/
def avecsR (t : Fin r) : Fin (d + 1) → K := fun i => alg.alpha t (eA i 0)

/-- `a_t(u) = ∑_i u_i α_t(e_{i,0})` as a linear form. -/
def aform (t : Fin r) : (Fin (d + 1) → K) →ₗ[K] K where
  toFun u := ∑ i, u i * avecsR alg t i
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.mul_sum, mul_assoc]

theorem aform_apply (t : Fin r) (u : Fin (d + 1) → K) :
    aform alg t u = ∑ i, u i * avecsR alg t i := rfl

/-- `b(y) = (β_t(emb y))_t`. -/
def bmap : (Fin m → K) →ₗ[K] (Fin r → K) := bvec alg ∘ₗ emb

theorem bmap_apply (y : Fin m → K) (t : Fin r) : bmap alg y t = alg.beta t (emb y) := rfl

theorem bmap_injective : Function.Injective (bmap alg) :=
  (G1 alg).comp emb_injective

theorem φ_apply_apply_R (i : Fin (d + 1)) (y : Fin m → K) (t : Fin r) :
    φ alg i y t = avecsR alg t i * alg.beta t (emb y) := rfl

theorem emb_ne_zero_R {y : Fin m → K} (hy : y ≠ 0) :
    (emb y : Matrix (Fin 2) (Fin m) K) ≠ 0 := by
  intro h
  apply hy
  apply emb_injective (K := K) (m := m)
  rw [h, map_zero]

/-- **(SN)** from (N2): if `a_t(u) b_t(y) = 0` for all `t` and `y ≠ 0`, then `u = 0`. -/
theorem psi_nonsing_R (h2 : SN2 alg) (u : Fin (d + 1) → K) (y : Fin m → K) (hy : y ≠ 0)
    (h : ∀ t, aform alg t u * alg.beta t (emb y) = 0) : u = 0 := by
  have hli := h2 (emb y) (emb_ne_zero_R hy)
  rw [Fintype.linearIndependent_iff] at hli
  funext i
  apply hli u
  funext t
  have := h t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← this, aform_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  show u j * (alg.alpha t (eA j 0) * alg.beta t (emb y)) = _
  simp only [avecsR]
  ring

/-- **The family `E_y`** (prose (6), (S_y)): for `y` with `F_i(y) = 0` for all `i` there is a
linear `E : K^n → K^m` with `a_{t,0} b_t(E u) = a_t(u) b_t(y)`. -/
theorem exists_family (y : Fin m → K) (hN : ∀ i, Fq alg i y = 0) :
    ∃ E : (Fin (d + 1) → K) →ₗ[K] (Fin m → K),
      ∀ u t, avecsR alg t 0 * alg.beta t (emb (E u)) = aform alg t u * alg.beta t (emb y) := by
  classical
  -- `f_j(y) ∈ J = f_0(U)` for every `j` (prose: `Ψ(X, y) ⊆ J`)
  have hz : ∀ j : Fin (d + 1), ∃ z, φ alg 0 z = φ alg j y := by
    intro j
    refine Fin.cases ⟨y, rfl⟩ (fun i => ?_) j
    have h0 := hN i
    have : φ alg i.succ y ∈ J alg := by
      rw [← π_eq_zero_iff]
      exact h0
    obtain ⟨z, hz⟩ := this
    exact ⟨z, hz⟩
  choose z hz using hz
  let g : (Fin (d + 1) → K) →ₗ[K] (Fin m → K) :=
    { toFun := fun u => ∑ j, u j • z j
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.smul_sum, smul_smul] }
  have hg : ∀ u, g u = ∑ j, u j • z j := fun _ => rfl
  refine ⟨g, fun u t => ?_⟩
  have h := congrFun (congrArg (φ alg 0) (hg u)) t
  rw [map_sum] at h
  simp only [map_smul] at h
  rw [Finset.sum_apply] at h
  simp only [Pi.smul_apply, smul_eq_mul, hz] at h
  rw [← φ_apply_apply_R, h, aform_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [φ_apply_apply_R]
  ring

/-- `E_y` is injective for `y ≠ 0` (by (SN)). -/
theorem family_injective (h2 : SN2 alg) {y : Fin m → K} (hy : y ≠ 0)
    (E : (Fin (d + 1) → K) →ₗ[K] (Fin m → K))
    (hE : ∀ u t, avecsR alg t 0 * alg.beta t (emb (E u)) = aform alg t u * alg.beta t (emb y)) :
    Function.Injective E := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  apply psi_nonsing_R alg h2 u y hy
  intro t
  rw [← hE u t, hu, map_zero, map_zero, mul_zero]

/-- The subspace `Y_Z = {y : b_t(y) = 0 for t ∈ Z}`. -/
def ySub (Z : Finset (Fin r)) : Submodule K (Fin m → K) := (coordZero Z).comap (bmap alg)

theorem mem_ySub {Z : Finset (Fin r)} {y : Fin m → K} :
    y ∈ ySub alg Z ↔ ∀ t ∈ Z, alg.beta t (emb y) = 0 := Iff.rfl

/-- `dim Y_Z ≥ m − |Z|`. -/
theorem finrank_ySub_ge (Z : Finset (Fin r)) : m ≤ finrank K (ySub alg Z) + Z.card := by
  classical
  let pr : (Fin r → K) →ₗ[K] (Z → K) := LinearMap.pi fun t : Z => LinearMap.proj (t : Fin r)
  have hker : LinearMap.ker (pr ∘ₗ bmap alg) = ySub alg Z := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, mem_ySub]
    constructor
    · intro h t ht
      have := congrFun h ⟨t, ht⟩
      simpa [pr, bmap_apply] using this
    · intro h
      funext t
      simpa [pr, bmap_apply] using h t t.2
  have hrn := LinearMap.finrank_range_add_finrank_ker (pr ∘ₗ bmap alg)
  rw [hker, Module.finrank_fin_fun] at hrn
  have hle : finrank K (LinearMap.range (pr ∘ₗ bmap alg)) ≤ Z.card := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  omega

/-- **Truncation** (prose (9)). A subspace `N` with `dim N = s ≥ 2` meets some `Y_Z` with
`dim Y_Z + s ≤ m + 2` in a subspace of dimension at least two. -/
theorem exists_truncation (N : Submodule K (Fin m → K)) (hN : 2 ≤ finrank K N) :
    ∃ Z : Finset (Fin r), 2 ≤ finrank K (N ⊓ ySub alg Z : Submodule K _) ∧
      finrank K (ySub alg Z) + finrank K N ≤ m + 2 := by
  classical
  set s := finrank K N with hs
  set Nb : Submodule K (Fin r → K) := N.map (bmap alg) with hNb
  have hNbdim : finrank K Nb = s :=
    ((Submodule.equivMapOfInjective _ (bmap_injective alg) N).finrank_eq).symm
  obtain ⟨Z, hZc, hZ⟩ := exists_coords Nb (s - 2) (by omega)
  refine ⟨Z, ?_, ?_⟩
  · -- lower bound from `dim Y_Z ≥ m − |Z|`
    have h1 := finrank_ySub_ge alg Z
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq N (ySub alg Z)
    have h3 : finrank K (N ⊔ ySub alg Z : Submodule K _) ≤ m := by
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_fin_fun]
    omega
  · -- upper bound from `exists_coords`
    have hmap : (N ⊓ ySub alg Z : Submodule K _).map (bmap alg) = Nb ⊓ coordZero Z := by
      ext x
      constructor
      · rintro ⟨y, ⟨hyN, hyZ⟩, rfl⟩
        exact ⟨⟨y, hyN, rfl⟩, hyZ⟩
      · rintro ⟨⟨y, hyN, rfl⟩, hyZ⟩
        exact ⟨y, ⟨hyN, hyZ⟩, rfl⟩
    have h1 : finrank K (N ⊓ ySub alg Z : Submodule K _) = finrank K (Nb ⊓ coordZero Z :
        Submodule K _) := by
      rw [← hmap]
      exact (Submodule.equivMapOfInjective _ (bmap_injective alg) _).finrank_eq
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq N (ySub alg Z)
    have h3 : finrank K (N ⊔ ySub alg Z : Submodule K _) ≤ m := by
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_fin_fun]
    omega

/-- **Chain** (prose (13) together with (S)): an injective `E`, scalars `μ_t` with
`b_t(E y) = μ_t a_t(y)`, and linearly independent `ξ₀, ξ₁, ξ₂` with
`μ_t (a_t(ξ₀) a_t(ξ₂) − a_t(ξ₁)²) = 0` for all `t`. -/
def HasChain : Prop :=
  ∃ (E : (Fin (d + 1) → K) →ₗ[K] (Fin m → K)) (μ : Fin r → K) (ξ : Fin 3 → Fin (d + 1) → K),
    Function.Injective E ∧ LinearIndependent K ξ ∧
    (∀ t y, alg.beta t (emb (E y)) = μ t * aform alg t y) ∧
    ∀ t, μ t * (aform alg t (ξ 0) * aform alg t (ξ 2) - aform alg t (ξ 1) ^ 2) = 0

/-- **A chain from two kernel vectors in a tight position** (prose §3.2–§3.3). -/
theorem hasChain_of_pair (h1 : SN1 alg) (h2 : SN2 alg) (hd : 2 ≤ d) (Z : Finset (Fin r))
    (hZ : finrank K (ySub alg Z) ≤ d + 2) (y₀ y₁ : Fin m → K) (hy₀ : y₀ ≠ 0)
    (hy₁ : ∀ κ : K, y₁ - κ • y₀ ≠ 0) (hy₀Z : y₀ ∈ ySub alg Z) (hy₁Z : y₁ ∈ ySub alg Z)
    (hN₀ : ∀ i, Fq alg i y₀ = 0) (hN₁ : ∀ i, Fq alg i y₁ = 0) : HasChain alg := by
  classical
  obtain ⟨E₀, hE₀⟩ := exists_family alg y₀ hN₀
  obtain ⟨E₁, hE₁⟩ := exists_family alg y₁ hN₁
  have hinj₀ := family_injective alg h2 hy₀ E₀ hE₀
  -- the ranges lie in `Y_Z`
  have hrange : ∀ (y : Fin m → K) (E : (Fin (d + 1) → K) →ₗ[K] (Fin m → K)),
      y ∈ ySub alg Z → (∀ u t, avecsR alg t 0 * alg.beta t (emb (E u)) =
        aform alg t u * alg.beta t (emb y)) → LinearMap.range E ≤ ySub alg Z := by
    rintro y E hy hE _ ⟨u, rfl⟩ t ht
    have h := hE u t
    rw [(mem_ySub alg).mp hy t ht, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (h1 t)
  have hdim : finrank K (LinearMap.range E₀ ⊔ LinearMap.range E₁ : Submodule K _) ≤
      finrank K (Fin (d + 1) → K) + 1 := by
    rw [Module.finrank_fin_fun]
    exact (Submodule.finrank_mono (sup_le (hrange y₀ E₀ hy₀Z hE₀) (hrange y₁ E₁ hy₁Z hE₁))).trans
      hZ
  obtain ⟨ξ₀, ξ₁, ξ₂, hξ₀, r₁, r₂⟩ :=
    exists_chain E₀ E₁ hinj₀ hdim (by rw [Module.finrank_fin_fun]; omega)
  -- in coordinates: `b_t(y₁) a_t(ξ₀) = b_t(y₀) a_t(ξ₁)` and the next relation
  set l₀ : Fin r → K := fun t => alg.beta t (emb y₀) with hl₀
  set l₁ : Fin r → K := fun t => alg.beta t (emb y₁) with hl₁
  have coord : ∀ (x x' : Fin (d + 1) → K), E₁ x = E₀ x' →
      ∀ t, l₁ t * aform alg t x = l₀ t * aform alg t x' := by
    intro x x' h t
    have e₁ := hE₁ x t
    have e₀ := hE₀ x' t
    rw [h] at e₁
    rw [hl₀, hl₁]
    linear_combination e₀ - e₁
  have c₁ := coord ξ₀ ξ₁ r₁
  have c₂ := coord ξ₁ ξ₂ r₂
  have hind : LinearIndependent K ![ξ₀, ξ₁, ξ₂] := by
    refine chain_linearIndependent (aform alg) l₀ l₁ ?_ ?_ hξ₀ c₁ c₂
    · intro u hu
      exact psi_nonsing_R alg h2 u y₀ hy₀ fun t => by rw [mul_comm]; exact hu t
    · intro κ u hu
      refine psi_nonsing_R alg h2 u (y₁ - κ • y₀) (hy₁ κ) fun t => ?_
      rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, mul_comm]
      exact hu t
  refine ⟨E₀, fun t => l₀ t / avecsR alg t 0, ![ξ₀, ξ₁, ξ₂], hinj₀, hind, ?_, ?_⟩
  · intro t y
    have h := hE₀ y t
    have ha : avecsR alg t 0 ≠ 0 := h1 t
    field_simp
    linear_combination h
  · intro t
    have hq := chain_quadric (l₀ t) (l₁ t) _ _ _ (c₁ t) (c₂ t)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [div_mul_eq_mul_div, hq, zero_div]

/-- **Every normalized decomposition of `⟨n,2,m⟩` of length `r ≤ (n+2)m + n − 3`,
`n = d + 1 ≥ 5`, `m ≥ n + 1`, has a chain** (prose §1–§3.3 together). -/
theorem hasChain_of_length (h1 : SN1 alg) (h2 : SN2 alg) (hd : 4 ≤ d) (hm : d + 2 ≤ m)
    (hr : r + 3 ≤ (d + 3) * m + (d + 1)) : HasChain alg := by
  classical
  obtain ⟨N, hNdim, hN⟩ := exists_common_kernel_rect alg h1 h2 hd (by omega) hr
  obtain ⟨Z, hZ2, hZ⟩ := exists_truncation alg N (by omega)
  set N' : Submodule K (Fin m → K) := N ⊓ ySub alg Z with hN'
  -- two independent vectors in `N'`
  have hpos : 0 < finrank K N' := by omega
  obtain ⟨y₀, hy₀N', hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hpos)
  have hlt : K ∙ y₀ < N' := by
    refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr hy₀N') fun h => ?_
    have := finrank_span_singleton (K := K) hy₀
    rw [h] at this
    omega
  obtain ⟨y₁, hy₁N', hy₁⟩ := IsConcreteLE.exists_of_lt hlt
  refine hasChain_of_pair alg h1 h2 (by omega) Z (by omega) y₀ y₁ hy₀ ?_ hy₀N'.2 hy₁N'.2
    (hN y₀ hy₀N'.1) (hN y₁ hy₁N'.1)
  intro κ h
  apply hy₁
  rw [sub_eq_zero.mp h]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y₀)

end Family

end Rect
end YangBounds

/-! ## Axiom check (output appears in the build log)

Expected for each: `[propext, Classical.choice, Quot.sound]`. -/

#print axioms YangBounds.Rect.psi_nonsing_R
#print axioms YangBounds.Rect.exists_family
#print axioms YangBounds.Rect.family_injective
#print axioms YangBounds.Rect.exists_truncation
#print axioms YangBounds.Rect.hasChain_of_pair
#print axioms YangBounds.Rect.hasChain_of_length
