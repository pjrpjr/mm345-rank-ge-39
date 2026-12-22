module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.N4Quotient

@[expose] public section

/-!
# `⟨4,2,m⟩`: the coupling (C), the return span `U_*`, (Gdim) and (P5)

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the coupling (C), the return span `U_*`, (Gdim) and (P5) for `⟨4,2,m⟩`. Needed
for the end theorems `yang_plus_one_all`, `plus_one_bundle`, `rank_four_two_five_eq_32`
(`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-n4/N4Coupling.lean` (stage 2 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Source: the proof proposal `erkundung/n2n/chatgpt-n4-beweisfassung.md`, §3.1 (the return maps
depend linearly on `y`) and §3.3 (`G_i`, `U_*`, (C), (Gdim), `G_1(D) ⊆ M` and the case of
disjoint images); `erkundung/n2n/chatgpt-moonshot-n4-alle-m.md`, §2 (`G_x` for every `x`,
`U_*` independent of the completion, (P5)).

## Setting

`alg` is a normalized decomposition with (N1) (`h1 : SN1 alg`), `D = commonKer alg`,
`U = Y/D`, `f_x = fX alg x : U → Q`.

* `retMap alg h1 x : D → Y`, `y ↦ E_y x`, defined by `b(E_y x) = a(x) ⊘ u ⊙ b(y)`
  (`bmap_retMap`); it is linear in `y` and in `x` (`retMap_add`, `retMap_smul`), agrees with every
  return map of `N4Barrier` (`retMap_eq_of_isFamily`) and has `E_y x₀ = y`
  (`retMap_single_zero`).
* `Gmap alg h1 x = π ∘ retMap alg h1 x : D → U` (the prose `G_x`, `G_i = G_{x_i}`);
  `Gmap_single_zero`: `G_{x₀} = 0`.
* `Ystar alg h1 = ∑_x E_·(x)(D) = ∑_{y ∈ D} E_y(X) ⊆ Y` and `Ustar alg h1 = ∑_x G_x(D) ⊆ U`
  (the prose `U_*`).

## Main results

* `coupling` (prose (C)): `f_x (G_{x'} y) = f_{x'} (G_x y)` for all `x, x'`.
* `map_bmap_Ystar`, `commonKer_le_Ystar`, `map_mkQ_Ystar`: `b(∑ E_y(X)) = 𝒜 ⊙ b(D)`, the sum
  contains `D`, and its image in `U` is `U_*`.
* `finrank_Ustar` (prose (Gdim)): `dim U_* + s = dim (𝒜 ⊙ b(D))`.
* `iSup_range_Gmap_completion`: `U_* = G_{w_1}(D) + … + G_{w_d}(D)` for every completion.
* `n4_P5` (prose (P5)): with (QS), `s ≥ 2` gives `dim U_* ≥ 5` for `⟨4,2,m⟩` at the generic
  point.
-/

namespace YangBounds
namespace N4

open Module YangN4Haupt Rect Square
open YangN4Lemma13 (quotF)

universe u

/-! ## The return maps as linear maps -/

section Return

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- `y ↦ a(x) ⊘ u ⊙ b(y)` as a linear map. -/
def psiLin (x : Fin (d + 1) → K) : (Fin m → K) →ₗ[K] (Fin r → K) where
  toFun y := psiU alg x y
  map_add' y y' := by
    funext t
    simp only [psiU, map_add, Pi.add_apply]
    ring
  map_smul' c y := by
    funext t
    simp only [psiU, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem psiU_add_left (x x' : Fin (d + 1) → K) (y : Fin m → K) :
    psiU alg (x + x') y = psiU alg x y + psiU alg x' y := by
  funext t
  simp only [psiU, map_add, Pi.add_apply]
  ring

theorem psiU_smul_left (c : K) (x : Fin (d + 1) → K) (y : Fin m → K) :
    psiU alg (c • x) y = c • psiU alg x y := by
  funext t
  simp only [psiU, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- `a(x₀) ⊘ u = 1`: `a(x₀) ⊘ u ⊙ b(y) = b(y)`. -/
theorem psiU_single_zero (h1 : SN1 alg) (y : Fin m → K) :
    psiU alg (Pi.single 0 1) y = bmap alg y := by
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

theorem psiU_mem_range_bmap (h1 : SN1 alg) (x : Fin (d + 1) → K) {y : Fin m → K}
    (hy : y ∈ commonKer alg) : psiU alg x y ∈ LinearMap.range (bmap alg) :=
  prodSpan_le_range_bmap alg h1 le_rfl (psiU_mem_prodSpan alg x hy)

/-- **The return maps** `y ↦ E_y x` on `D`, as a linear map (prose §3.1: "Die Familie hängt
linear von y ab"), defined through `b(E_y x) = a(x) ⊘ u ⊙ b(y)` and the injectivity of `b`. -/
noncomputable def retMap (h1 : SN1 alg) (x : Fin (d + 1) → K) :
    commonKer alg →ₗ[K] (Fin m → K) :=
  (LinearEquiv.ofInjective (bmap alg) (bmap_injective alg)).symm.toLinearMap ∘ₗ
    ((psiLin alg x) ∘ₗ (commonKer alg).subtype).codRestrict (LinearMap.range (bmap alg))
      (fun y => psiU_mem_range_bmap alg h1 x y.2)

variable (h1 : SN1 alg)

theorem bmap_retMap (x : Fin (d + 1) → K) (y : commonKer alg) :
    bmap alg (retMap alg h1 x y) = psiU alg x y := by
  rw [retMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← LinearEquiv.ofInjective_apply (h := bmap_injective alg), LinearEquiv.apply_symm_apply]
  rfl

theorem retMap_eq_iff (x : Fin (d + 1) → K) (y : commonKer alg) (z : Fin m → K) :
    retMap alg h1 x y = z ↔ bmap alg z = psiU alg x y := by
  constructor
  · rintro rfl
    exact bmap_retMap alg h1 x y
  · intro h
    exact bmap_injective alg ((bmap_retMap alg h1 x y).trans h.symm)

/-- `E_y x₀ = y`. -/
theorem retMap_single_zero (y : commonKer alg) : retMap alg h1 (Pi.single 0 1) y = y :=
  (retMap_eq_iff alg h1 _ y y).mpr (psiU_single_zero alg h1 y).symm

theorem retMap_add (x x' : Fin (d + 1) → K) :
    retMap alg h1 (x + x') = retMap alg h1 x + retMap alg h1 x' := by
  refine LinearMap.ext fun y => (retMap_eq_iff alg h1 _ y _).mpr ?_
  rw [LinearMap.add_apply, map_add, bmap_retMap, bmap_retMap, psiU_add_left]

theorem retMap_smul (c : K) (x : Fin (d + 1) → K) :
    retMap alg h1 (c • x) = c • retMap alg h1 x := by
  refine LinearMap.ext fun y => (retMap_eq_iff alg h1 _ y _).mpr ?_
  rw [LinearMap.smul_apply, map_smul, bmap_retMap, psiU_smul_left]

/-- **`G_x : D → U`**, `G_x(y) = π(E_y x)` (prose §3.3, Moonshot §2). -/
noncomputable def Gmap (x : Fin (d + 1) → K) :
    commonKer alg →ₗ[K] (Fin m → K) ⧸ commonKer alg :=
  (commonKer alg).mkQ ∘ₗ retMap alg h1 x

theorem Gmap_apply (x : Fin (d + 1) → K) (y : commonKer alg) :
    Gmap alg h1 x y = Submodule.Quotient.mk (retMap alg h1 x y) := rfl

/-- `G_{x₀} = 0`. -/
theorem Gmap_single_zero : Gmap alg h1 (Pi.single 0 1) = 0 := by
  refine LinearMap.ext fun y => ?_
  rw [Gmap_apply, retMap_single_zero, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  exact y.2

theorem Gmap_add (x x' : Fin (d + 1) → K) :
    Gmap alg h1 (x + x') = Gmap alg h1 x + Gmap alg h1 x' := by
  rw [Gmap, retMap_add, LinearMap.comp_add]
  rfl

theorem Gmap_smul (c : K) (x : Fin (d + 1) → K) :
    Gmap alg h1 (c • x) = c • Gmap alg h1 x := by
  rw [Gmap, retMap_smul, LinearMap.comp_smul]
  rfl

/-! ## The coupling (C) -/

/-- `f_x (G_{x'} y) = [a(x) ⊙ a(x') ⊘ u ⊙ b(y)]`. -/
theorem fX_Gmap (x x' : Fin (d + 1) → K) (y : commonKer alg) :
    fX alg x (Gmap alg h1 x' y) = π alg (fun t => aform alg t x * psiU alg x' y t) := by
  rw [Gmap_apply, fX_mk, starMap_apply]
  congr 1
  funext t
  show aform alg t x * bmap alg (retMap alg h1 x' y) t = _
  rw [bmap_retMap]

/-- **(C)** (prose §3.3): `f_x G_{x'} = f_{x'} G_x` for all `x, x' ∈ X`. -/
theorem coupling (x x' : Fin (d + 1) → K) (y : commonKer alg) :
    fX alg x (Gmap alg h1 x' y) = fX alg x' (Gmap alg h1 x y) := by
  rw [fX_Gmap, fX_Gmap]
  congr 1
  funext t
  simp only [psiU]
  ring

/-! ## The return span `U_*` and (Gdim) -/

/-- `∑_{y ∈ D} E_y(X) = ∑_x {E_y x : y ∈ D} ⊆ Y`. -/
noncomputable def Ystar : Submodule K (Fin m → K) := ⨆ x, LinearMap.range (retMap alg h1 x)

/-- **The return span** `U_* = ∑_x G_x(D) ⊆ U`. -/
noncomputable def Ustar : Submodule K ((Fin m → K) ⧸ commonKer alg) :=
  ⨆ x, LinearMap.range (Gmap alg h1 x)

/-- `b(∑_{y ∈ D} E_y(X)) = 𝒜 ⊙ b(D)`. -/
theorem map_bmap_Ystar : (Ystar alg h1).map (bmap alg) = prodSpan alg (commonKer alg) := by
  refine le_antisymm ?_ ?_
  · rw [Ystar, Submodule.map_iSup]
    refine iSup_le fun x => ?_
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    rw [bmap_retMap]
    exact psiU_mem_prodSpan alg x y.2
  · rw [prodSpan, Submodule.span_le]
    rintro _ ⟨x, y, hy, rfl⟩
    refine ⟨retMap alg h1 x ⟨y, hy⟩, ?_, bmap_retMap alg h1 x ⟨y, hy⟩⟩
    exact (le_iSup (fun x => LinearMap.range (retMap alg h1 x)) x) ⟨⟨y, hy⟩, rfl⟩

/-- The sum contains `D`, because `E_y x₀ = y`. -/
theorem commonKer_le_Ystar : commonKer alg ≤ Ystar alg h1 := by
  intro y hy
  refine (le_iSup (fun x => LinearMap.range (retMap alg h1 x)) (Pi.single 0 1)) ⟨⟨y, hy⟩, ?_⟩
  exact retMap_single_zero alg h1 ⟨y, hy⟩

/-- The image of `∑_{y ∈ D} E_y(X)` in `U` is `U_*`. -/
theorem map_mkQ_Ystar : (Ystar alg h1).map (commonKer alg).mkQ = Ustar alg h1 := by
  rw [Ystar, Ustar, Submodule.map_iSup]
  refine iSup_congr fun x => ?_
  rw [Gmap, LinearMap.range_comp]

/-- **(Gdim)** (prose §3.3): `dim U_* = dim (𝒜 ⊙ b(D)) − s`. -/
theorem finrank_Ustar :
    finrank K (Ustar alg h1) + finrank K (commonKer alg) =
      finrank K (prodSpan alg (commonKer alg)) := by
  have h := YangN4Lemma13.finrank_map_add_finrank_inf_ker (commonKer alg).mkQ (Ystar alg h1)
  rw [map_mkQ_Ystar, Submodule.ker_mkQ, inf_eq_right.mpr (commonKer_le_Ystar alg h1)] at h
  have hb := (Submodule.equivMapOfInjective (bmap alg) (bmap_injective alg) (Ystar alg h1)).finrank_eq
  rw [map_bmap_Ystar] at hb
  omega

/-- `U_*` is spanned by the `G_{w_j}(D)` of any completion (Moonshot §2: "hängt der
Rückkehrspann nicht von der Ergänzungsbasis ab"). -/
theorem iSup_range_Gmap_completion {w : Fin d → Fin (d + 1) → K}
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin (d + 1) → Fin (d + 1) → K)) :
    (⨆ j, LinearMap.range (Gmap alg h1 (w j))) = Ustar alg h1 := by
  refine le_antisymm (iSup_le fun j => le_iSup (fun x => LinearMap.range (Gmap alg h1 x)) _) ?_
  set S : Submodule K ((Fin m → K) ⧸ commonKer alg) := ⨆ j, LinearMap.range (Gmap alg h1 (w j))
  have hspan := hw.span_eq_top_of_card_eq_finrank (by simp)
  have hall : ∀ x : Fin (d + 1) → K, ∀ y, Gmap alg h1 x y ∈ S := by
    intro x
    have hx : x ∈ Submodule.span K (Set.range
        (Fin.cons (Pi.single 0 1) w : Fin (d + 1) → Fin (d + 1) → K)) := by
      rw [hspan]
      exact Submodule.mem_top
    refine Submodule.span_induction (p := fun x _ => ∀ y, Gmap alg h1 x y ∈ S) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩ y
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [Gmap_single_zero]
      · simp only [Fin.cons_succ]
        exact (le_iSup (fun j => LinearMap.range (Gmap alg h1 (w j))) j) ⟨y, rfl⟩
    · intro y
      have h0 : Gmap alg h1 0 = 0 := by
        have := Gmap_smul alg h1 0 0
        simpa using this
      simp [h0]
    · intro x x' _ _ hx hx' y
      rw [Gmap_add, LinearMap.add_apply]
      exact S.add_mem (hx y) (hx' y)
    · intro c x _ hx y
      rw [Gmap_smul, LinearMap.smul_apply]
      exact S.smul_mem c (hx y)
  refine iSup_le fun x => ?_
  rintro _ ⟨y, rfl⟩
  exact hall x y

end Return

/-! ## `G_1(D) ⊆ M` and the case of disjoint images -/

section Mspace

variable {K : Type u} [Field K] {e m r : ℕ} (alg : BilinearAlgorithm K (e + 2) 2 m r)
  (h1 : SN1 alg)

end Mspace

/-! ## The case `n = 4` -/

section N4

variable {K : Type u} [Field K] {m r : ℕ}

/-- Abstract form of the case of disjoint images: for maps `f_1, f_2, f_3 : U → Q` and
`G_1, G_2, G_3 : D → U` with `f_i G_j = f_j G_i`, if `im f̄_2 ∩ im f̄_3 = 0` and
`ker f̄_2 = ker f̄_3`, then `G_2(D), G_3(D) ⊆ M`. -/
theorem range_le_mSpace_of_disjoint {Dv Uv Qv : Type*} [AddCommGroup Dv] [Module K Dv]
    [AddCommGroup Uv] [Module K Uv] [AddCommGroup Qv] [Module K Qv]
    (f : Fin 3 → Uv →ₗ[K] Qv) (G : Fin 3 → Dv →ₗ[K] Uv)
    (hC : ∀ i j y, f i (G j y) = f j (G i y))
    (hdisj : LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) = ⊥)
    (hker : LinearMap.ker (quotF f 0) = LinearMap.ker (quotF f 1)) :
    LinearMap.range (G 1) ≤ mSpace f ∧ LinearMap.range (G 2) ≤ mSpace f := by
  -- `f̄_2 G_3 = f̄_3 G_2`, and both sides lie in `im f̄_2 ∩ im f̄_3 = 0`
  have hC' : ∀ y, quotF f 0 (G 2 y) = quotF f 1 (G 1 y) := fun y => by
    show (LinearMap.range (f 0)).mkQ (f 1 (G 2 y)) = (LinearMap.range (f 0)).mkQ (f 2 (G 1 y))
    rw [hC]
  have hzero : ∀ y, quotF f 0 (G 2 y) = 0 ∧ quotF f 1 (G 1 y) = 0 := fun y => by
    have hmem : quotF f 0 (G 2 y) ∈ LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) :=
      ⟨⟨_, rfl⟩, by rw [hC']; exact ⟨_, rfl⟩⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    exact ⟨hmem, by rw [← hC']; exact hmem⟩
  have hM : ∀ z, z ∈ LinearMap.ker (quotF f 0) → z ∈ mSpace f := by
    intro z hz
    simp only [mSpace, Submodule.mem_iInf]
    intro j
    fin_cases j
    · exact hz
    · show z ∈ LinearMap.ker (quotF f 1)
      rw [← hker]
      exact hz
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine hM _ ?_
    rw [hker]
    exact (hzero y).2
  · rintro _ ⟨y, rfl⟩
    exact hM _ (hzero y).1

/-- **(P5)** (prose §3.3 with (P_s), Moonshot §2): for a decomposition of `⟨4,2,m⟩` without zero
terms, at the generic normal form, `s ≥ 2` gives `dim U_* ≥ 5`. -/
theorem n4_P5 (alg : BilinearAlgorithm K 4 2 m r) (hα : ∀ t, alg.alpha t ≠ 0)
    (hs : 2 ≤ finrank (GField K 3) (commonKer (genAlgR alg))) :
    5 ≤ finrank (GField K 3) (Ustar (genAlgR alg) (genSN1R alg hα)) := by
  have hP := n4_multi_kernel_bound alg hα le_rfl hs
  have hG := finrank_Ustar (genAlgR alg) (genSN1R alg hα)
  omega

end N4

end N4
end YangBounds

#print axioms YangBounds.N4.bmap_retMap
#print axioms YangBounds.N4.retMap_single_zero
#print axioms YangBounds.N4.retMap_add
#print axioms YangBounds.N4.retMap_smul
#print axioms YangBounds.N4.Gmap_single_zero
#print axioms YangBounds.N4.coupling
#print axioms YangBounds.N4.map_bmap_Ystar
#print axioms YangBounds.N4.commonKer_le_Ystar
#print axioms YangBounds.N4.map_mkQ_Ystar
#print axioms YangBounds.N4.finrank_Ustar
#print axioms YangBounds.N4.iSup_range_Gmap_completion
#print axioms YangBounds.N4.n4_P5
