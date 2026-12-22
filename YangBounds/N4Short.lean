module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.N4Coupling
public import YangBounds.N4Defect

@[expose] public section

/-!
# `⟨4,2,m⟩`: the H-kernel (HK), the quadratic image bound (Qmin) and the quadratic shortening
(Qshort)

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the H-kernel, (Qmin) and the quadratic shortening for `⟨4,2,m⟩`, used by
`N4Branch.lean`. Needed for the end theorems `yang_plus_one_all`, `plus_one_bundle`,
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-n4/N4Short.lean` (stage 5 there). Declarations that no end theorem
needs were removed in the clean-up round; sources, plans, tasks and stage names below refer to that
origin.

Source: the proof proposal `erkundung/n2n/chatgpt-n4-beweisfassung.md`, §3.5 ((HK), (Qshort))
and §3.6 ((Qmin)).

## The augmentation `H̃` in coordinates

`Hmap f (v₁, v₂, v₃) = (f₂v₁ + f₃v₂, −f₁v₁ + f₃v₃, −f₁v₂ − f₂v₃)` (prose §2.2, Lean indices
`f 0, f 1, f 2` for the prose `f₁, f₂, f₃`). `range_skewExt_eq_Hmap`: its image is the image of
the alternating augmentation `skewExt (sumMap f)` of the earlier stages, so `h = rk Hmap f`.

## Main results

* `hk_bound` (prose (HK)): for `f_i G_j = f_j G_i`, the map `Γ(y) = (G₃y, −G₂y, G₁y)` lands in
  `ker H̃` and has kernel `⋂ ker G_i`, so `s − d ≤ 3 dim U − h`.
* `quad_linearIndependent`: (QS) as linear independence of the `(d+1)(d+2)/2` weighted products
  `κ ⊙ μ ⊙ a_i ⊙ a_j`, `i ≤ j`, for every coordinatewise unit `κ`.
* `quad_min` (prose (Qmin), in a stronger form): for every `0 ≠ y ∈ D`,
  `dim Sym² X ≤ dim ∑_x f_x(U_*) + m`. The prose states it for `s = 1` and with equality; here
  only the inequality is shown, and for every `y ≠ 0` in `D`, any `s`, any `d`.
* `innerKer` (prose `D₀ = ⋂_i ker G_i = {y ∈ D : E_y(X) ⊆ D}`), basis-free as `⋂_x ker G_x`;
  `iInf_ker_Gmap_completion`: it is `⋂_j ker G_{w_j}` for every completion.
* `quad_short` (prose (Qshort)): `d = dim D₀ > 0` gives `d + dim Sym² X ≤ m + 1`.
* `n4_hk`, `n4_quad_min`, `n4_innerKer_eq_bot`, `n4_hk_small`: the case `n = 4`; for `m ≤ 9`,
  `D₀ = 0` and `s + h ≤ 3 dim U`.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace N4

open Module YangN4Haupt Rect Square
open YangN4Lemma13 (quotF)
open Lemma13Prime (sCore)

universe u v w

/-! ## `H̃` in coordinates -/

section Hmap

variable {K : Type u} [Field K] {U : Type v} [AddCommGroup U] [Module K U]
  {Q : Type w} [AddCommGroup Q] [Module K Q]

/-- **`H̃` in coordinates** (prose §2.2): `(v₁, v₂, v₃) = (c₁₂, c₁₃, c₂₃)` and
`H̃(v₁, v₂, v₃) = (f₂v₁ + f₃v₂, −f₁v₁ + f₃v₃, −f₁v₂ − f₂v₃)`. -/
def Hmap (f : Fin 3 → U →ₗ[K] Q) : (U × U × U) →ₗ[K] (Fin 3 → Q) where
  toFun v := ![f 1 v.1 + f 2 v.2.1, -f 0 v.1 + f 2 v.2.2, -f 0 v.2.1 - f 1 v.2.2]
  map_add' a b := by
    funext i
    fin_cases i <;> simp <;> abel
  map_smul' c a := by
    funext i
    fin_cases i <;> simp [smul_add, smul_sub]

theorem Hmap_apply (f : Fin 3 → U →ₗ[K] Q) (v : U × U × U) :
    Hmap f v = ![f 1 v.1 + f 2 v.2.1, -f 0 v.1 + f 2 v.2.2, -f 0 v.2.1 - f 1 v.2.2] := rfl

/-- The alternating matrix with entries `c₁₂ = v₁`, `c₁₃ = v₂`, `c₂₃ = v₃`. -/
def skewOf (v : U × U × U) : Fin 3 → Fin 3 → U :=
  ![![0, v.1, v.2.1], ![-v.1, 0, v.2.2], ![-v.2.1, -v.2.2, 0]]

theorem skewOf_mem (v : U × U × U) : skewOf v ∈ skewSpace K U 3 := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> simp [skewOf]

/-- `v ↦ skewOf v` as a linear map into the alternating matrices. -/
def skewLin : (U × U × U) →ₗ[K] skewSpace K U 3 where
  toFun v := ⟨skewOf v, skewOf_mem v⟩
  map_add' a b := by
    apply Subtype.ext
    funext i j
    fin_cases i <;> fin_cases j <;> simp [skewOf, add_comm]
  map_smul' c a := by
    apply Subtype.ext
    funext i j
    fin_cases i <;> fin_cases j <;> simp [skewOf]

theorem range_skewLin : LinearMap.range (skewLin (K := K) (U := U)) = ⊤ := by
  rw [LinearMap.range_eq_top]
  rintro ⟨c, hd, hs⟩
  refine ⟨(c 0 1, c 0 2, c 1 2), Subtype.ext ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> simp [skewLin, skewOf, hd, hs 0 1, hs 0 2, hs 1 2]

theorem skewExt_skewLin (f : Fin 3 → U →ₗ[K] Q) (v : U × U × U) :
    skewExt (sumMap f) (skewLin v) = Hmap f v := by
  funext i
  fin_cases i
  · simp [skewLin, skewOf, Hmap, sumMap_apply, Fin.sum_univ_three]
  · simp [skewLin, skewOf, Hmap, sumMap_apply, Fin.sum_univ_three]
  · simp [skewLin, skewOf, Hmap, sumMap_apply, Fin.sum_univ_three]
    abel

/-- `im H̃ = im Hmap`: `h` is the rank of `Hmap f`. -/
theorem range_skewExt_eq_Hmap (f : Fin 3 → U →ₗ[K] Q) :
    LinearMap.range (skewExt (sumMap f)) = LinearMap.range (Hmap f) := by
  rw [← LinearMap.range_comp_of_range_eq_top (skewExt (sumMap f)) range_skewLin]
  congr 1
  exact LinearMap.ext (skewExt_skewLin f)

/-- **(HK)** (prose §3.5), abstract form: for maps `f_i : U → Q` and `G_i : D → U` with the
coupling `f_i G_j = f_j G_i`, the map `Γ(y) = (G₃y, −G₂y, G₁y)` lands in `ker H̃` and has kernel
`⋂_i ker G_i`; hence `s + h ≤ 3 dim U + dim ⋂_i ker G_i`. -/
theorem hk_bound [FiniteDimensional K U] {Dv : Type*} [AddCommGroup Dv] [Module K Dv]
    [FiniteDimensional K Dv] (f : Fin 3 → U →ₗ[K] Q) (G : Fin 3 → Dv →ₗ[K] U)
    (hC : ∀ i j y, f i (G j y) = f j (G i y)) :
    finrank K Dv + finrank K (LinearMap.range (Hmap f)) ≤
      3 * finrank K U + finrank K (⨅ j, LinearMap.ker (G j) : Submodule K Dv) := by
  let Γ : Dv →ₗ[K] U × U × U := (G 2).prod ((-G 1).prod (G 0))
  have hΓ : LinearMap.range Γ ≤ LinearMap.ker (Hmap f) := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Hmap_apply]
    funext i
    fin_cases i
    · simp [Γ, hC 1 2 y]
    · simp [Γ, hC 0 2 y]
    · simp [Γ, hC 0 1 y]
  have hker : LinearMap.ker Γ = ⨅ j, LinearMap.ker (G j) := by
    ext y
    simp only [LinearMap.mem_ker, Submodule.mem_iInf]
    have hΓy : Γ y = (G 2 y, -G 1 y, G 0 y) := rfl
    rw [hΓy]
    constructor
    · intro h j
      have h2 := congrArg Prod.fst h
      have h1 := congrArg (fun z => z.2.1) h
      have h0 := congrArg (fun z => z.2.2) h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h2 h1 h0
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    · intro h
      simp [h 0, h 1, h 2]
  have h1 := LinearMap.finrank_range_add_finrank_ker Γ
  have h2 := LinearMap.finrank_range_add_finrank_ker (Hmap f)
  have h3 := Submodule.finrank_mono hΓ
  rw [hker] at h1
  rw [Module.finrank_prod, Module.finrank_prod] at h2
  omega

end Hmap

/-! ## Completions: `f_x`, `G_x` as combinations of a completion -/

section Completion

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- Every `x ∈ X` is a combination of a completion `(x₀, w)`. -/
theorem exists_coeffs_completion {w : Fin d → Fin (d + 1) → K}
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin (d + 1) → Fin (d + 1) → K))
    (x : Fin (d + 1) → K) :
    ∃ c : Fin (d + 1) → K,
      ∑ k, c k • (Fin.cons (Pi.single 0 1) w : Fin (d + 1) → Fin (d + 1) → K) k = x := by
  have hspan := hw.span_eq_top_of_card_eq_finrank (by simp)
  have hx : x ∈ Submodule.span K (Set.range
      (Fin.cons (Pi.single 0 1) w : Fin (d + 1) → Fin (d + 1) → K)) := by
    rw [hspan]
    exact Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun K).mp hx

/-- `f_{x₀} = 0`. -/
theorem fX_single_zero : fX alg (Pi.single 0 1) = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
  simp [starMap_single_zero]

variable (h1 : SN1 alg)

theorem Gmap_zero : Gmap alg h1 0 = 0 := by
  have := Gmap_smul alg h1 0 0
  simpa using this

theorem Gmap_sum {ι : Type*} (s : Finset ι) (c : ι → K) (v : ι → Fin (d + 1) → K) :
    Gmap alg h1 (∑ k ∈ s, c k • v k) = ∑ k ∈ s, c k • Gmap alg h1 (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Gmap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Gmap_add, Gmap_smul, ih]

variable {alg} {w : Fin d → Fin (d + 1) → K}
  (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin (d + 1) → Fin (d + 1) → K))
include hw

omit h1 in
/-- `f_x = ∑_j c_j f_{w_j}` for a completion `w`. -/
theorem exists_fX_completion (x : Fin (d + 1) → K) :
    ∃ c : Fin d → K, fX alg x = ∑ j, c j • fX alg (w j) := by
  obtain ⟨c, hc⟩ := exists_coeffs_completion hw x
  refine ⟨fun j => c j.succ, ?_⟩
  rw [← hc, fX_sum, Fin.sum_univ_succ]
  simp [fX_single_zero]

/-- `G_x = ∑_j c_j G_{w_j}` for a completion `w`. -/
theorem exists_Gmap_completion (x : Fin (d + 1) → K) :
    ∃ c : Fin d → K, Gmap alg h1 x = ∑ j, c j • Gmap alg h1 (w j) := by
  obtain ⟨c, hc⟩ := exists_coeffs_completion hw x
  refine ⟨fun j => c j.succ, ?_⟩
  rw [← hc, Gmap_sum, Fin.sum_univ_succ]
  simp [Gmap_single_zero]

omit h1 in
/-- `∑_x f_x(S) = ∑_j f_{w_j}(S)` for every completion `w` and every `S ⊆ U`. -/
theorem iSup_map_fX_completion (S : Submodule K ((Fin m → K) ⧸ commonKer alg)) :
    (⨆ j, S.map (fX alg (w j))) = ⨆ x, S.map (fX alg x) := by
  refine le_antisymm (iSup_le fun j => le_iSup (fun x => S.map (fX alg x)) _) ?_
  refine iSup_le fun x => ?_
  obtain ⟨c, hc⟩ := exists_fX_completion hw x
  rintro _ ⟨u, hu, rfl⟩
  rw [hc, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _
    ((le_iSup (fun j => S.map (fX alg (w j))) j) ⟨u, hu, rfl⟩)

end Completion

/-! ## (QS) as linear independence, (Qmin), (Qshort) -/

section Quad

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

theorem aform_single (t : Fin r) (i : Fin (d + 1)) :
    aform alg t (Pi.single i 1) = avecsR alg t i := by
  classical
  rw [aform_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- **(QS) as linear independence** (prose §3.2): for an injective `E` with
`b_t(E x) = μ_t a_t(x)` and every coordinatewise unit `κ`, the products
`κ ⊙ μ ⊙ a_i ⊙ a_j`, `i ≤ j`, are linearly independent. -/
theorem quad_linearIndependent (hQ : QuadPolar alg) (E : (Fin (d + 1) → K) →ₗ[K] (Fin m → K))
    (μ : Fin r → K) (hE : Function.Injective E)
    (hS : ∀ t x, alg.beta t (emb (E x)) = μ t * aform alg t x) (κ : Fin r → K)
    (hκ : ∀ t, κ t ≠ 0) :
    LinearIndependent K (fun p : Square.UTIdx d => fun t =>
      κ t * (μ t * avecsR alg t p.1.1 * avecsR alg t p.1.2)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set c : Fin (d + 1) → Fin (d + 1) → K := fun i j => if h : i ≤ j then g ⟨(i, j), h⟩ else 0
    with hcdef
  have hconv : ∀ X : Fin (d + 1) → Fin (d + 1) → K,
      ∑ i, ∑ j, c i j * X i j = ∑ p : Square.UTIdx d, g p * X p.1.1 p.1.2 := by
    intro X
    rw [← Fintype.sum_prod_type' (fun i j => c i j * X i j)]
    have : ∀ q : Fin (d + 1) × Fin (d + 1), c q.1 q.2 * X q.1 q.2 =
        if h : q.1 ≤ q.2 then g ⟨q, h⟩ * X q.1 q.2 else 0 := by
      intro q
      by_cases h : q.1 ≤ q.2 <;> simp [hcdef, h]
    simp only [this]
    rw [← Finset.sum_filter_of_ne (p := fun q : Fin (d + 1) × Fin (d + 1) => q.1 ≤ q.2)
      (fun q _ hq => by by_contra h; simp [h] at hq)]
    rw [Finset.sum_subtype _ (p := fun q : Fin (d + 1) × Fin (d + 1) => q.1 ≤ q.2) (by simp)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [p.2]
  have hc0 : c = 0 := by
    refine quadric_injective alg hQ E μ hE hS c (fun i j hji => ?_) (fun t => ?_)
    · simp [hcdef, not_le.mpr hji]
    · have ht := congrFun hg t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
      have h' : κ t * (μ t * ∑ i, ∑ j, c i j * avecsR alg t i * avecsR alg t j) = 0 := by
        have := hconv (fun i j => avecsR alg t i * avecsR alg t j)
        simp only [mul_assoc] at this ⊢
        rw [this, Finset.mul_sum, Finset.mul_sum, ← ht]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      exact (mul_eq_zero.mp h').resolve_left (hκ t)
  intro p
  have := congrFun (congrFun hc0 p.1.1) p.1.2
  simpa [hcdef, p.2] using this

variable (h1 : SN1 alg)

/-- The products `f_x(G_{x'} y)`, `x, x' ∈ X`, span a subspace of `∑_x f_x(U_*)`. -/
theorem fX_Gmap_mem (x x' : Fin (d + 1) → K) (y : commonKer alg) :
    fX alg x (Gmap alg h1 x' y) ∈
      (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)) :=
  (le_iSup (fun x => (Ustar alg h1).map (fX alg x)) x)
    ⟨_, (le_iSup (fun x => LinearMap.range (Gmap alg h1 x)) x') ⟨y, rfl⟩, rfl⟩

/-- **(Qmin)** (prose §3.6): for every `0 ≠ y ∈ D`, the weighted quadric space
`𝔔_y = ⟨μ_y ⊙ a(x) ⊙ a(x')⟩` has dimension `dim Sym² X`, lies in `ker W`, and its image in
`Q = ker W / J` lies in `∑_x f_x(U_*)`; hence `dim Sym² X ≤ dim ∑_x f_x(U_*) + m`. -/
theorem quad_min (h2 : SN2 alg) (hQ : QuadPolar alg) (y : commonKer alg)
    (hy : (y : Fin m → K) ≠ 0) :
    Fintype.card (Square.UTIdx d) ≤
      finrank K (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)) + m := by
  classical
  obtain ⟨E, hE⟩ := exists_isFamily alg y.2
  have hEi := isFamily_injective alg h2 hy hE
  set μ : Fin r → K := fun t => alg.beta t (emb (y : Fin m → K)) / avecsR alg t 0 with hμ
  have hS : ∀ t x, alg.beta t (emb (E x)) = μ t * aform alg t x := isFamily_mu alg h1 hE
  set v : Square.UTIdx d → Fin r → K := fun p t =>
    1 * (μ t * avecsR alg t p.1.1 * avecsR alg t p.1.2) with hv
  have hli : LinearIndependent K v :=
    quad_linearIndependent alg hQ E μ hEi hS (fun _ => 1) (fun _ => one_ne_zero)
  set S := Submodule.span K (Set.range v)
  have hS10 : finrank K S = Fintype.card (Square.UTIdx d) := finrank_span_eq_card hli
  have hmap := YangN4Lemma13.finrank_map_add_finrank_inf_ker (π alg) S
  have hJ : finrank K (S ⊓ LinearMap.ker (π alg) : Submodule K _) ≤ m := by
    have hk : LinearMap.ker (π alg) = J alg := Submodule.ker_mkQ _
    have hJm : finrank K (J alg) = m := finrank_J alg h1
    rw [hk]
    exact (Submodule.finrank_mono inf_le_right).trans hJm.le
  have hle : S.map (π alg) ≤
      (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    have hvp : π alg (v p) = fX alg (Pi.single p.1.1 1) (Gmap alg h1 (Pi.single p.1.2 1) y) := by
      rw [fX_Gmap]
      congr 1
      funext t
      simp only [hv, hμ, psiU, aform_single]
      ring
    rw [SetLike.mem_coe, hvp]
    exact fX_Gmap_mem alg h1 _ _ y
  have := Submodule.finrank_mono hle
  omega

/-- **The inner kernel** `D₀ = ⋂_x ker G_x = {y ∈ D : E_y(X) ⊆ D}` (prose §3.5). -/
noncomputable def innerKer : Submodule K (commonKer alg) := ⨅ x, LinearMap.ker (Gmap alg h1 x)

theorem retMap_mem_of_innerKer {y : commonKer alg} (hy : y ∈ innerKer alg h1)
    (x : Fin (d + 1) → K) : retMap alg h1 x y ∈ commonKer alg := by
  have := (Submodule.mem_iInf _).mp hy x
  rw [LinearMap.mem_ker, Gmap_apply, Submodule.Quotient.mk_eq_zero] at this
  exact this

/-- **(Qshort)** (prose §3.5): if `d = dim D₀ > 0`, then `d + dim Sym² X ≤ m + 1`. -/
theorem quad_short (h2 : SN2 alg) (hQ : QuadPolar alg)
    (hd : 0 < finrank K (innerKer alg h1)) :
    finrank K (innerKer alg h1) + Fintype.card (Square.UTIdx d) ≤ m + 1 := by
  classical
  set D₀ := innerKer alg h1 with hD₀
  set d₀ := finrank K D₀ with hd₀
  set DY : Submodule K (Fin m → K) := D₀.map (commonKer alg).subtype with hDY
  have hDYdim : finrank K DY = d₀ :=
    ((Submodule.equivMapOfInjective _ (commonKer alg).injective_subtype D₀).finrank_eq).symm
  set A : Submodule K (Fin r → K) := DY.map (bmap alg) with hA
  have hAdim : finrank K A = d₀ := by
    rw [← hDYdim]
    exact ((Submodule.equivMapOfInjective _ (bmap_injective alg) DY).finrank_eq).symm
  -- `d₀ − 1` coordinates on which `b(D₀)` projects onto
  obtain ⟨Z, hZc, hZ⟩ := exists_coords A (d₀ - 1) (by omega)
  -- a nonzero `y ∈ D₀` with `b(y) = 0` on `Z`
  have hD'1 : 1 ≤ finrank K (DY ⊓ ySub alg Z : Submodule K (Fin m → K)) := by
    have h1' := finrank_ySub_ge alg Z
    have h2' := Submodule.finrank_sup_add_finrank_inf_eq DY (ySub alg Z)
    have h3 : finrank K (DY ⊔ ySub alg Z : Submodule K _) ≤ m := by
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_fin_fun]
    omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := DY ⊓ ySub alg Z)
    (fun h => by rw [h, finrank_bot] at hD'1; omega)
  obtain ⟨⟨y', hy'D⟩, hy'D₀, rfl⟩ := Submodule.mem_map.mp hy.1
  have hyZ : ∀ t ∈ Z, alg.beta t (emb y') = 0 := (mem_ySub alg).mp hy.2
  set y'' : commonKer alg := ⟨y', hy'D⟩
  -- the space `V₀ = 𝒜² ⊙ b(D₀)`
  set V₀ : Submodule K (Fin r → K) := Submodule.span K
    {z | ∃ x x', ∃ y ∈ D₀, psiU alg x (retMap alg h1 x' y) = z} with hV₀
  have hV₀B : V₀ ≤ LinearMap.range (bmap alg) := by
    rw [hV₀, Submodule.span_le]
    rintro _ ⟨x, x', y, hy, rfl⟩
    exact psiU_mem_range_bmap alg h1 x (retMap_mem_of_innerKer alg h1 hy x')
  have hAV : A ≤ V₀ := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Pi.single 0 1, Pi.single 0 1, z, hz, ?_⟩
    rw [retMap_single_zero alg h1, psiU_single_zero alg h1]
    rfl
  -- the ten products `𝒜² ⊙ b(y)`
  set v : Square.UTIdx d → Fin r → K := fun p =>
    psiU alg (Pi.single p.1.1 1) (retMap alg h1 (Pi.single p.1.2 1) y'') with hv
  obtain ⟨E, hE⟩ := exists_isFamily alg hy'D
  have hy'0' : y' ≠ 0 := hy0
  have hEi := isFamily_injective alg h2 hy'0' hE
  set μ : Fin r → K := fun t => alg.beta t (emb y') / avecsR alg t 0 with hμ
  have hS : ∀ t x, alg.beta t (emb (E x)) = μ t * aform alg t x := isFamily_mu alg h1 hE
  have hvform : v = fun p t => (avecsR alg t 0)⁻¹ *
      (μ t * avecsR alg t p.1.1 * avecsR alg t p.1.2) := by
    funext p t
    have hb := congrFun (bmap_retMap alg h1 (Pi.single p.1.2 1) y'') t
    rw [bmap_apply] at hb
    simp only [hv, psiU, hb, hμ, aform_single]
    ring
  have hli : LinearIndependent K v := by
    rw [hvform]
    exact quad_linearIndependent alg hQ E μ hEi hS _ (fun t => inv_ne_zero (h1 t))
  set W := Submodule.span K (Set.range v)
  have hWdim : finrank K W = Fintype.card (Square.UTIdx d) := finrank_span_eq_card hli
  have hWV : W ≤ V₀ := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨_, _, y'', hy'D₀, rfl⟩
  have hWC : W ≤ coordZero Z := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩ t ht
    have hb := congrFun (bmap_retMap alg h1 (Pi.single p.1.2 1) y'') t
    rw [bmap_apply] at hb
    have hz : alg.beta t (emb (y'' : Fin m → K)) = 0 := hyZ t ht
    simp only [hv, psiU, hb, hz, mul_zero, zero_div]
  -- the modular count `dim A + dim (V₀ ∩ C) ≤ dim V₀ + dim (A ∩ C)`
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq A (V₀ ⊓ coordZero Z)
  have hsup : finrank K (A ⊔ (V₀ ⊓ coordZero Z) : Submodule K _) ≤ m := by
    refine (Submodule.finrank_mono (sup_le hAV inf_le_left)).trans ?_
    refine (Submodule.finrank_mono hV₀B).trans ?_
    rw [LinearMap.finrank_range_of_inj (bmap_injective alg), Module.finrank_fin_fun]
  have hinf : finrank K (A ⊓ (V₀ ⊓ coordZero Z) : Submodule K _) ≤ 1 := by
    have := Submodule.finrank_mono (inf_le_inf_left A (inf_le_right : V₀ ⊓ coordZero Z ≤ _))
    omega
  have hW := Submodule.finrank_mono (le_inf hWV hWC)
  omega

end Quad

/-! ## The case `n = 4` -/

section N4

variable {K : Type u} [Field K] {m r : ℕ} (alg : BilinearAlgorithm K 4 2 m r) (h1 : SN1 alg)

theorem card_pairs_three : Fintype.card (Square.UTIdx 3) = 10 := by decide

/-- **(Qmin) for `n = 4`**: for every `0 ≠ y ∈ D`, `10 ≤ dim ∑_x f_x(U_*) + m`. -/
theorem n4_quad_min (h2 : SN2 alg) (hQ : QuadPolar alg) (hs : 1 ≤ finrank K (commonKer alg)) :
    10 ≤ finrank K (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)) +
      m := by
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := commonKer alg)
    (fun h => by rw [h, finrank_bot] at hs; omega)
  have := quad_min alg h1 h2 hQ ⟨y, hy⟩ hy0
  rwa [card_pairs_three] at this


/-- **`D₀ = 0` for `m ≤ 9`** (prose §3.5 with (Qshort)). -/
theorem n4_innerKer_eq_bot (h2 : SN2 alg) (hQ : QuadPolar alg) (hm : m ≤ 9) :
    finrank K (innerKer alg h1) = 0 := by
  by_contra h
  have := quad_short alg h1 h2 hQ (Nat.pos_of_ne_zero h)
  rw [card_pairs_three] at this
  omega

variable {w : Fin 3 → Fin 4 → K}
  (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K))
include hw

/-- `⋂_j ker G_{w_j} = D₀` for every completion. -/
theorem iInf_ker_Gmap_completion :
    (⨅ j, LinearMap.ker (Gmap alg h1 (w j))) = innerKer alg h1 := by
  refine le_antisymm ?_ (le_iInf fun j => iInf_le (fun x => LinearMap.ker (Gmap alg h1 x)) _)
  refine le_iInf fun x => ?_
  obtain ⟨c, hc⟩ := exists_Gmap_completion h1 hw x
  intro y hy
  rw [LinearMap.mem_ker, hc, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hy j), smul_zero]

/-- **(HK) for `n = 4`**: `s + h ≤ 3 dim U + dim D₀` for every completion, with
`f_j = f_{w_j}` and `h = rk H̃`. -/
theorem n4_hk :
    finrank K (commonKer alg) +
        finrank K (LinearMap.range (skewExt (sumMap fun j => fX alg (w j)))) ≤
      3 * finrank K ((Fin m → K) ⧸ commonKer alg) + finrank K (innerKer alg h1) := by
  have h := hk_bound (fun j => fX alg (w j)) (fun j => Gmap alg h1 (w j))
    (fun i j y => coupling alg h1 (w i) (w j) y)
  rw [iInf_ker_Gmap_completion alg h1 hw] at h
  rw [range_skewExt_eq_Hmap]
  exact h

include h1 in
/-- **(HK) with (Qshort) for `m ≤ 9`**: `s + h ≤ 3 dim U`. -/
theorem n4_hk_small (h2 : SN2 alg) (hQ : QuadPolar alg) (hm : m ≤ 9) :
    finrank K (commonKer alg) +
        finrank K (LinearMap.range (skewExt (sumMap fun j => fX alg (w j)))) ≤
      3 * finrank K ((Fin m → K) ⧸ commonKer alg) := by
  have h := n4_hk alg h1 hw
  rw [n4_innerKer_eq_bot alg h1 h2 hQ hm] at h
  omega

end N4

end N4
end YangBounds

#print axioms YangBounds.N4.range_skewExt_eq_Hmap
#print axioms YangBounds.N4.hk_bound
#print axioms YangBounds.N4.exists_coeffs_completion
#print axioms YangBounds.N4.iSup_map_fX_completion
#print axioms YangBounds.N4.quad_linearIndependent
#print axioms YangBounds.N4.quad_min
#print axioms YangBounds.N4.quad_short
#print axioms YangBounds.N4.n4_quad_min
#print axioms YangBounds.N4.n4_innerKer_eq_bot
#print axioms YangBounds.N4.iInf_ker_Gmap_completion
#print axioms YangBounds.N4.n4_hk
#print axioms YangBounds.N4.n4_hk_small
