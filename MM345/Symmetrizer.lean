module

public import MM345.Component
public import MM345.PencilVanishing

@[expose] public section

/-!
# Symmetrizer bounds (`eq:kernel`, `S₀` quotient, `R₁` bound, `z = 9` contradiction)

Proves all case exclusions for `⟨3, 4, 5⟩` at length `r ≤ 38` over any algebraically closed
field `K` (arbitrary characteristic):

1. `sym_kernel_bound` (`eq:kernel`): `Z ≠ ⊥`, `C ∈ T`, `k = rank C < p` ⇒
   `z + p ≤ (s - k) * f + k + 1`.
2. `S0_sub` and quotient projection `T → Hom(K^p, K^s ⧸ S₀)`: `z + p ≤ (s - d₀) * f + 1`.
3. `rank_one_subspace_le_one`: when `p = 3, f = 3, s = 5, S₀ = ⊥, z ≥ 10`, the set
   `{C ∈ T | rank C ≤ 1}` is a subspace of dimension `≤ 1`, so `finrank T ≤ 1 + 3 = 4`.
4. `z_eq_nine_contra`: when `p = 3, f = 3, s = 5, r ≤ 38, z = 9, d = 5, e = 7, S₀ = ⊥`,
   `eq:phys` forces `∀ u ≠ 0, dim T(u) = 5`, so every nonzero `J ∈ L` is injective `3 → 5`,
   hence `ℓ ≤ 3` (`inj_space_3_5_le_three`); then `9 = z ≤ 3 * dim L(u) ≤ 3 * ℓ ≤ 9` gives
   `ℓ = 3`, `dim L(u) = 3`, and `B_Z(u) = F ⊗ L(u)` for all `u ≠ 0`. On each 2-plane `ker (m_i)`,
   `cubic_pencil_singular` rules out `rank (V_i * Fmat) = 2`, so `rank (V_i) ≤ 1` for all `i`,
   contradicting `split_flattening` (`60 ≤ 38`).
-/

namespace MM345

open scoped BigOperators Matrix
open Matrix Module

universe u

variable {K : Type u} [Field K] {p f s r : ℕ}

private lemma exists_ne_zero_of_lm_ne_zero {K : Type u} [Field K] {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : M →ₗ[K] N} (hf : f ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra h; push Not at h; exact hf (LinearMap.ext h)

private def linMatEquiv (K : Type u) [Field K] (a b : ℕ) :
    ((Fin a → K) →ₗ[K] (Fin b → K)) ≃ₗ[K] (Fin a × Fin b → K) where
  toFun L p := L (Pi.single p.1 1) p.2
  invFun f := {
    toFun := fun x j => ∑ i : Fin a, x i * f (i, j)
    map_add' := fun _ _ => funext fun _ => by simp [add_mul, Finset.sum_add_distrib]
    map_smul' := fun _ _ => funext fun _ => by simp [mul_assoc, Finset.mul_sum]
  }
  left_inv L := LinearMap.ext fun x => funext fun j => by
    have hx : x = ∑ i : Fin a, x i • Pi.single i (1 : K) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    simp [map_sum, map_smul, Finset.sum_apply]
  right_inv f := funext fun ⟨i, j⟩ => by simp [Pi.single_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace NormAlgData

variable (nd : NormAlgData K p f s r)

/-- Common kernel `S₀ = ⋂_{z ∈ Z, v ∈ K^p} ker (B_t(v)) ⊆ K^s`. -/
noncomputable def S0sub (hp : 0 < p) : Submodule K (Fin s → K) where
  carrier := {w | ∀ (z : nd.Zsub) (v : Fin p → K), nd.Bt hp z v *ᵥ w = 0}
  add_mem' {w₁ w₂} h₁ h₂ z v := by rw [Matrix.mulVec_add, h₁ z v, h₂ z v, add_zero]
  zero_mem' _ _ := Matrix.mulVec_zero _
  smul_mem' c w h z v := by rw [Matrix.mulVec_smul, h z v, smul_zero]

/-- **`eq:kernel` (Peng–Wu)** in quotient form: for any `W ⊆ K^s` killed by all `B_t(v)`
(`t ∈ Z, v ∈ ker C`) and any `C_ker ⊆ K^p` with `C_ker ≠ ⊥`,
`z + dim C_ker ≤ (s - dim W) * f + 1`. -/
theorem growth_annihilates (hp : 0 < p) (hs : 0 < s) (hZ : nd.Zsub ≠ ⊥)
    (U : Submodule K (Fin p → K)) (hU : U ≠ ⊥)
    (W : Submodule K (Fin s → K))
    (hkill : ∀ (z : nd.Zsub) (v : Fin p → K), v ∈ U → ∀ w ∈ W, nd.Bt hp z v *ᵥ w = 0) :
    finrank K nd.Zsub + finrank K U ≤ (s - finrank K W) * f + 1 := by
  let MU : Submodule K (Fin r → K) := U.map nd.mVec
  have hMU_dim : finrank K MU = finrank K U :=
    ((Submodule.equivMapOfInjective nd.mVec (nd.mVec_injective hs) U).finrank_eq).symm
  have hMU_ne : MU ≠ ⊥ := fun h0 => by
    have := hMU_dim; rw [h0, finrank_bot] at this
    exact hU (Submodule.finrank_eq_zero.mp this.symm)
  have hg := growth_lemma MU nd.Zsub hMU_ne hZ fun x hx z hz hxz =>
    nd.no_zp_M_Z hp x (by rcases hx with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩) z hz hxz
  -- `prodSub MU Z` embeds into `β_F({B' : ∀ w ∈ W, B' *ᵥ w = 0})` of dimension `(s - dim W) * f`!
  let AnnB : Submodule K (Matrix (Fin f) (Fin s) K) := {
    carrier := {B' | ∀ w ∈ W, B' *ᵥ w = 0}
    add_mem' := fun h₁ h₂ w hw => by rw [Matrix.add_mulVec, h₁ w hw, h₂ w hw, add_zero]
    zero_mem' := fun _ _ => Matrix.zero_mulVec _
    smul_mem' := fun c B' h w hw => by rw [Matrix.smul_mulVec, h w hw, smul_zero]
  }
  have hAnn_dim : finrank K AnnB = (s - finrank K W) * f := by
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let eW := Submodule.prodEquivOfIsCompl W W' hW'
    have hdimW' : finrank K W' = s - finrank K W := by
      have := Submodule.finrank_add_eq_of_isCompl hW'
      rw [Module.finrank_pi, Fintype.card_fin] at this; omega
    let toF : AnnB ≃ₗ[K] (Fin f → W' →ₗ[K] K) := {
      toFun := fun B' c => {
        toFun := fun w => (B'.val *ᵥ w.val) c
        map_add' := fun _ _ => by simp [Matrix.mulVec_add]
        map_smul' := fun _ _ => by simp [Matrix.mulVec_smul]
      }
      invFun := fun g => ⟨Matrix.of fun c a => g c (eW.symm (Pi.single a 1)).2, fun w hw => by
        ext c
        have hw_exp : w = ∑ a : Fin s, w a • Pi.single a (1 : K) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hproj : (eW.symm w).2 = 0 := by
          have : eW.symm w = (⟨w, hw⟩, 0) :=
            eW.symm_apply_eq.mpr (by change w = w + 0; simp)
          rw [this]
        have hval : ∑ a : Fin s, g c (eW.symm (Pi.single a 1)).2 * w a = g c (eW.symm w).2 := by
          conv_rhs => rw [hw_exp]
          have hmap : (eW.symm (∑ a : Fin s, w a • Pi.single a (1 : K))).2 =
              ∑ a : Fin s, w a • (eW.symm (Pi.single a (1 : K))).2 := by
            rw [map_sum, Prod.snd_sum]
            exact Finset.sum_congr rfl fun a _ => by rw [map_smul, Prod.smul_snd]
          rw [hmap, map_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
        simpa [Matrix.mulVec, dotProduct, hproj] using hval⟩
      left_inv := fun B' => Subtype.ext (by
        ext c a
        have heq : Pi.single a (1 : K) = (eW.symm (Pi.single a 1)).1.val + (eW.symm (Pi.single a 1)).2.val :=
          (congrArg id (eW.apply_symm_apply (Pi.single a 1))).symm
        have h1 : (B'.val *ᵥ (eW.symm (Pi.single a 1)).1.val) c = 0 :=
          congrFun (B'.property _ (eW.symm (Pi.single a 1)).1.property) c
        have h2 : (B'.val *ᵥ Pi.single a 1) c = (B'.val *ᵥ (eW.symm (Pi.single a 1)).2.val) c := by
          conv_lhs => rw [heq, Matrix.mulVec_add]
          simp [h1]
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2.symm)
      right_inv := fun g => funext fun c => LinearMap.ext fun w => by
        have hw_exp : w.val = ∑ a : Fin s, w.val a • Pi.single a (1 : K) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hval : ∑ a : Fin s, g c (eW.symm (Pi.single a 1)).2 * w.val a = g c (eW.symm w.val).2 := by
          conv_rhs => rw [hw_exp]
          have hmap : (eW.symm (∑ a : Fin s, w.val a • Pi.single a (1 : K))).2 =
              ∑ a : Fin s, w.val a • (eW.symm (Pi.single a (1 : K))).2 := by
            rw [map_sum, Prod.snd_sum]
            exact Finset.sum_congr rfl fun a _ => by rw [map_smul, Prod.smul_snd]
          rw [hmap, map_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
        have hp2 : (eW.symm w.val).2 = w := by
          have : eW.symm w.val = (0, w) :=
            eW.symm_apply_eq.mpr (by change w.val = 0 + w.val; simp)
          rw [this]
        simpa [Matrix.mulVec, dotProduct, hp2] using hval
      map_add' := fun _ _ => funext fun _ => LinearMap.ext fun _ => by simp [Matrix.add_mulVec]
      map_smul' := fun _ _ => funext fun _ => LinearMap.ext fun _ => by simp [Matrix.smul_mulVec]
    }
    rw [toF.finrank_eq, Module.finrank_pi_fintype]
    simp [Finset.sum_const, Module.finrank_linearMap_self K K W', hdimW', mul_comm]
  have hsub : prodSub MU nd.Zsub ≤ AnnB.map nd.betaFMap := by
    refine prodSub_le_iff.mpr ?_
    rintro _ ⟨u, hu, rfl⟩ z hz
    refine ⟨nd.Bt hp ⟨z, hz⟩ u, fun w hw => hkill ⟨z, hz⟩ u hu w hw, nd.betaFMap_Bt hp ⟨z, hz⟩ u⟩
  have hle : finrank K (prodSub MU nd.Zsub) ≤ (s - finrank K W) * f := by
    calc finrank K (prodSub MU nd.Zsub)
        ≤ finrank K (AnnB.map nd.betaFMap) := Submodule.finrank_mono hsub
      _ = finrank K AnnB := ((Submodule.equivMapOfInjective nd.betaFMap (nd.betaFMap_injective hp) AnnB).finrank_eq).symm
      _ = (s - finrank K W) * f := hAnn_dim
  rw [hMU_dim, add_comm] at hg
  omega

/-- Growth bound on `S₀`: if `Z ≠ ⊥`, then `z + p ≤ (s - dim S₀) * f + 1`. -/
theorem growth_S0 (hp : 0 < p) (hs : 0 < s) (hZ : nd.Zsub ≠ ⊥) :
    finrank K nd.Zsub + p ≤ (s - finrank K (nd.S0sub hp)) * f + 1 := by
  have h := nd.growth_annihilates hp hs hZ ⊤ (by
    intro h0; have : finrank K (⊤ : Submodule K (Fin p → K)) = p := by
      rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
    rw [h0, finrank_bot] at this; omega) (nd.S0sub hp) (fun z v _ w hw => hw z v)
  rwa [finrank_top, Module.finrank_pi, Fintype.card_fin] at h

/-- `eq:kernel` for any joint symmetrizer `C ∈ T` with `ker C ≠ ⊥`. -/
theorem sym_kernel_bound (hp : 0 < p) (hs : 0 < s) (hZ : nd.Zsub ≠ ⊥)
    {C : (Fin p → K) →ₗ[K] (Fin s → K)} (hC : C ∈ nd.Tsub) (hker : LinearMap.ker C ≠ ⊥) :
    finrank K nd.Zsub + finrank K (LinearMap.ker C) ≤
      (s - finrank K (LinearMap.range C)) * f + 1 :=
  nd.growth_annihilates hp hs hZ (LinearMap.ker C) hker (LinearMap.range C)
    fun z v hv w ⟨u, hu⟩ => by
      rw [← hu, nd.Tsub_joint_sym hp hC z u v, show C v = 0 from hv, Matrix.mulVec_zero]

/-- If `C ∈ T` has rank `1`, i.e., `finrank (range C) = 1`, then `∃ b s', C u = b u • s'`. -/
theorem rank_one_factor {C : (Fin p → K) →ₗ[K] (Fin s → K)}
    (hr : finrank K (LinearMap.range C) = 1) :
    ∃ (b : (Fin p → K) →ₗ[K] K) (w : Fin s → K),
      b ≠ 0 ∧ w ≠ 0 ∧ ∀ u, C u = b u • w := by
  have hex : ∃ w ∈ LinearMap.range C, w ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => by rw [h, finrank_bot] at hr; omega)
  obtain ⟨w, ⟨u₀, hu₀⟩, hw0⟩ := hex
  have hw_ne : (⟨w, ⟨u₀, hu₀⟩⟩ : LinearMap.range C) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  have hspan : ∀ y : LinearMap.range C, ∃ c : K, c • (⟨w, ⟨u₀, hu₀⟩⟩ : LinearMap.range C) = y := fun y => by
    have hsp : Submodule.span K {(⟨w, ⟨u₀, hu₀⟩⟩ : LinearMap.range C)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hw_ne, hr])
    exact Submodule.mem_span_singleton.mp (by rw [hsp]; trivial)
  let b : (Fin p → K) →ₗ[K] K := {
    toFun := fun u => Classical.choose (hspan ⟨C u, ⟨u, rfl⟩⟩)
    map_add' := fun u₁ u₂ => by
      have h1 := congrArg Subtype.val (Classical.choose_spec (hspan ⟨C (u₁ + u₂), ⟨u₁ + u₂, rfl⟩⟩))
      have h2 := congrArg Subtype.val (Classical.choose_spec (hspan ⟨C u₁, ⟨u₁, rfl⟩⟩))
      have h3 := congrArg Subtype.val (Classical.choose_spec (hspan ⟨C u₂, ⟨u₂, rfl⟩⟩))
      have h1' : Classical.choose (hspan ⟨C (u₁ + u₂), ⟨u₁ + u₂, rfl⟩⟩) • w = C u₁ + C u₂ :=
        h1.trans (map_add C u₁ u₂)
      have h2' : Classical.choose (hspan ⟨C u₁, ⟨u₁, rfl⟩⟩) • w = C u₁ := h2
      have h3' : Classical.choose (hspan ⟨C u₂, ⟨u₂, rfl⟩⟩) • w = C u₂ := h3
      have : (Classical.choose (hspan ⟨C (u₁ + u₂), ⟨u₁ + u₂, rfl⟩⟩) -
          (Classical.choose (hspan ⟨C u₁, ⟨u₁, rfl⟩⟩) +
           Classical.choose (hspan ⟨C u₂, ⟨u₂, rfl⟩⟩))) • w = 0 := by
        rw [sub_smul, add_smul, h1', h2', h3', sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hw0)
    map_smul' := fun c u => by
      have h1 := congrArg Subtype.val (Classical.choose_spec (hspan ⟨C (c • u), ⟨c • u, rfl⟩⟩))
      have h2 := congrArg Subtype.val (Classical.choose_spec (hspan ⟨C u, ⟨u, rfl⟩⟩))
      have h1' : Classical.choose (hspan ⟨C (c • u), ⟨c • u, rfl⟩⟩) • w = c • C u :=
        h1.trans (map_smul C c u)
      have h2' : Classical.choose (hspan ⟨C u, ⟨u, rfl⟩⟩) • w = C u := h2
      have : (Classical.choose (hspan ⟨C (c • u), ⟨c • u, rfl⟩⟩) -
          c * Classical.choose (hspan ⟨C u, ⟨u, rfl⟩⟩)) • w = 0 := by
        rw [sub_smul, mul_smul, h1', h2', sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hw0)
  }
  have hb_eq : ∀ u, C u = b u • w := fun u =>
    (congrArg Subtype.val (Classical.choose_spec (hspan ⟨C u, ⟨u, rfl⟩⟩))).symm
  have hb0 : b ≠ 0 := fun h0 => hw0 (by rw [← hu₀, hb_eq u₀, h0]; simp)
  exact ⟨b, w, hb0, hw0, hb_eq⟩

/-- When `p = 3, f = 3, s = 5, S₀ = ⊥, z ≥ 10`, we have `finrank T ≤ 4` (over `IsAlgClosed K`). -/
theorem finrank_T_le_four_of_z_ge_ten [IsAlgClosed K]
    (nd : NormAlgData K 3 3 5 r)
    (hz : 10 ≤ finrank K nd.Zsub)
    (hS0 : nd.S0sub (by decide) = ⊥) :
    finrank K nd.Tsub ≤ 4 := by
  have hZne : nd.Zsub ≠ ⊥ := fun h => by rw [h, finrank_bot] at hz; omega
  -- Step 1: NO map in `T` has rank `2`!
  have hno2 : ∀ C ∈ nd.Tsub, finrank K (LinearMap.range C) ≠ 2 := by
    intro C hC hr2
    have hnull := LinearMap.finrank_range_add_finrank_ker C
    rw [hr2, Module.finrank_pi, Fintype.card_fin] at hnull
    have hker1 : finrank K (LinearMap.ker C) = 1 := by omega
    have hker_ne : LinearMap.ker C ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker1; omega
    have hk := nd.sym_kernel_bound (by decide) (by decide) hZne hC hker_ne
    rw [hker1, hr2] at hk; omega
  -- Step 2: `R₁ = {C ∈ T | rank C ≤ 1}` is a subspace of `T`!
  let R1 : Submodule K ((Fin 3 → K) →ₗ[K] (Fin 5 → K)) := {
    carrier := {C | C ∈ nd.Tsub ∧ finrank K (LinearMap.range C) ≤ 1}
    add_mem' := fun {C₁ C₂} h₁ h₂ => ⟨nd.Tsub.add_mem h₁.1 h₂.1, by
      have hle : LinearMap.range (C₁ + C₂) ≤ LinearMap.range C₁ ⊔ LinearMap.range C₂ := by
        rintro _ ⟨u, rfl⟩; exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨u, rfl⟩)
          (Submodule.mem_sup_right ⟨u, rfl⟩)
      have hdim : finrank K (LinearMap.range (C₁ + C₂)) ≤ 2 := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range C₁) (LinearMap.range C₂)
        have h1 := Submodule.finrank_mono hle
        have hr1 := h₁.2
        have hr2 := h₂.2
        omega
      have hne := hno2 (C₁ + C₂) (nd.Tsub.add_mem h₁.1 h₂.1)
      omega⟩
    zero_mem' := ⟨nd.Tsub.zero_mem, by rw [LinearMap.range_zero, finrank_bot]; omega⟩
    smul_mem' := fun c C h => ⟨nd.Tsub.smul_mem c h.1, by
      have hle : LinearMap.range (c • C) ≤ LinearMap.range C := by
        rintro _ ⟨u, rfl⟩; exact Submodule.smul_mem _ c ⟨u, rfl⟩
      exact (Submodule.finrank_mono hle).trans h.2⟩
  }
  -- Step 3: `finrank R1 ≤ 1`!
  have hR1_le : finrank K R1 ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ finrank K R1 := by omega
    let eR := linMatEquiv K 3 5
    let R1' : Submodule K (Fin 3 × Fin 5 → K) := R1.map eR.toLinearMap
    have hR1'_dim : finrank K R1' = finrank K R1 := (eR.submoduleMap R1).finrank_eq.symm
    let bR' := Module.finBasis K R1'
    let bR (k : Fin (finrank K R1)) : R1 := (eR.submoduleMap R1).symm (bR' (finCongr hR1'_dim.symm k))
    let C₁ := (bR ⟨0, by omega⟩).val
    let C₂ := (bR ⟨1, by omega⟩).val
    have hli : LinearIndependent K ![C₁, C₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hg' : ∑ k : Fin 2, g k • bR' (finCongr hR1'_dim.symm ⟨k.val, by omega⟩) = 0 :=
        Subtype.ext (by
          have hmap := congrArg eR hg
          rw [map_zero, Fin.sum_univ_two] at hmap
          simpa [Fin.sum_univ_two, C₁, C₂, bR, map_add, map_smul] using hmap)
      exact Fintype.linearIndependent_iff.mp
        (bR'.linearIndependent.comp (fun k : Fin 2 => finCongr hR1'_dim.symm ⟨k.val, by omega⟩)
          (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))) g hg'
    have hC₁_ne : C₁ ≠ 0 := by intro h; exact hli.ne_zero 0 (by simpa using h)
    have hC₂_ne : C₂ ≠ 0 := by intro h; exact hli.ne_zero 1 (by simpa using h)
    have hr1 : finrank K (LinearMap.range C₁) = 1 := by
      have h1 : finrank K (LinearMap.range C₁) ≤ 1 := (bR ⟨0, by omega⟩).property.2
      have h2 : 0 < finrank K (LinearMap.range C₁) := by
        by_contra h0; push Not at h0
        have := Submodule.finrank_eq_zero.mp (by omega : finrank K (LinearMap.range C₁) = 0)
        exact hC₁_ne (LinearMap.ext fun u => by
          have : C₁ u ∈ (⊥ : Submodule K (Fin 5 → K)) := this ▸ ⟨u, rfl⟩; exact this)
      omega
    have hr2 : finrank K (LinearMap.range C₂) = 1 := by
      have h1 : finrank K (LinearMap.range C₂) ≤ 1 := (bR ⟨1, by omega⟩).property.2
      have h2 : 0 < finrank K (LinearMap.range C₂) := by
        by_contra h0; push Not at h0
        have := Submodule.finrank_eq_zero.mp (by omega : finrank K (LinearMap.range C₂) = 0)
        exact hC₂_ne (LinearMap.ext fun u => by
          have : C₂ u ∈ (⊥ : Submodule K (Fin 5 → K)) := this ▸ ⟨u, rfl⟩; exact this)
      omega
    obtain ⟨b₁, w₁, hb₁0, hw₁0, hC₁_eq⟩ := rank_one_factor hr1
    obtain ⟨b₂, w₂, hb₂0, hw₂0, hC₂_eq⟩ := rank_one_factor hr2
    have hsum_r : finrank K (LinearMap.range (C₁ + C₂)) ≤ 1 :=
      (R1.add_mem (bR ⟨0, by omega⟩).property (bR ⟨1, by omega⟩).property).2
    -- Either `b₁, b₂` are proportional, OR `w₁, w₂` are proportional!
    have hor : (∃ c : K, b₂ = c • b₁) ∨ (∃ c : K, w₂ = c • w₁) := by
      by_contra hneither; push Not at hneither
      obtain ⟨hnb, hnw⟩ := hneither
      -- Show `b₁, b₂` independent ⇒ find `u₁, u₂` with `b₁ u₁ = 1, b₂ u₁ = 0, b₁ u₂ = 0, b₂ u₂ = 1`!
      have hbli : LinearIndependent K ![b₁, b₂] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have : g 0 • b₁ + g 1 • b₂ = 0 := by simpa [Fin.sum_univ_two] using hg
        by_cases hg1 : g 1 = 0
        · rw [hg1, zero_smul, add_zero] at this
          intro i; fin_cases i
          · exact (smul_eq_zero.mp this).resolve_right hb₁0
          · exact hg1
        · exfalso; apply hnb (-(g 1)⁻¹ * g 0)
          have h1 : g 1 • b₂ = (-g 0) • b₁ :=
            (eq_neg_of_add_eq_zero_right this).trans (neg_smul _ _).symm
          have := congrArg ((g 1)⁻¹ • ·) h1
          simp only [smul_smul, inv_mul_cancel₀ hg1, one_smul] at this
          exact LinearMap.ext fun u => by
            have hu := LinearMap.congr_fun this u
            simp only [LinearMap.smul_apply, smul_eq_mul] at hu ⊢
            linear_combination hu
      have hwli : LinearIndependent K ![w₁, w₂] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have : g 0 • w₁ + g 1 • w₂ = 0 := by simpa [Fin.sum_univ_two] using hg
        by_cases hg1 : g 1 = 0
        · rw [hg1, zero_smul, add_zero] at this
          intro i; fin_cases i
          · exact (smul_eq_zero.mp this).resolve_right hw₁0
          · exact hg1
        · exfalso; apply hnw (-(g 1)⁻¹ * g 0)
          have h1 : g 1 • w₂ = (-g 0) • w₁ :=
            (eq_neg_of_add_eq_zero_right this).trans (neg_smul _ _).symm
          have := congrArg ((g 1)⁻¹ • ·) h1
          simp only [smul_smul, inv_mul_cancel₀ hg1, one_smul] at this
          exact funext fun u => by
            have hu := congrFun this u
            simp only [Pi.smul_apply, smul_eq_mul] at hu ⊢
            linear_combination hu
      -- `∃ u₁, b₁ u₁ ≠ 0 ∧ b₂ u₁ = 0` and `∃ u₂, b₁ u₂ = 0 ∧ b₂ u₂ ≠ 0`!
      have hex_u1 : ∃ u₁, b₁ u₁ ≠ 0 ∧ b₂ u₁ = 0 := by
        obtain ⟨u, hu⟩ : ∃ u, b₂ u = 0 ∧ b₁ u ≠ 0 := by
          by_contra hall; push Not at hall
          have : LinearMap.ker b₂ ≤ LinearMap.ker b₁ := fun u hu => by
            by_contra hne; exact hne (hall u hu)
          obtain ⟨u₀, hu₀⟩ := exists_ne_zero_of_lm_ne_zero hb₂0
          have hb1_eq : b₁ = (b₁ u₀ / b₂ u₀) • b₂ := LinearMap.ext fun u => by
            have hdiff : u - (b₂ u / b₂ u₀) • u₀ ∈ LinearMap.ker b₂ := by
              simp [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu₀]
            have := this hdiff
            simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
            simp only [LinearMap.smul_apply, smul_eq_mul, this]; ring
          have hb1u0 : b₁ u₀ ≠ 0 := fun h0 => hb₁0 (LinearMap.ext fun u => by
            have h := LinearMap.congr_fun hb1_eq u; simp only [LinearMap.smul_apply, smul_eq_mul, h0, zero_div, zero_mul] at h; exact h)
          refine hnb (b₂ u₀ / b₁ u₀) (LinearMap.ext fun u => ?_)
          have h := LinearMap.congr_fun hb1_eq u
          simp only [LinearMap.smul_apply, smul_eq_mul] at h ⊢
          rw [h]; field_simp [hu₀, hb1u0]
        exact ⟨u, hu.2, hu.1⟩
      have hex_u2 : ∃ u₂, b₁ u₂ = 0 ∧ b₂ u₂ ≠ 0 := by
        obtain ⟨u, hu⟩ : ∃ u, b₁ u = 0 ∧ b₂ u ≠ 0 := by
          by_contra hall; push Not at hall
          have : LinearMap.ker b₁ ≤ LinearMap.ker b₂ := fun u hu => by
            by_contra hne; exact hne (hall u hu)
          obtain ⟨u₀, hu₀⟩ := exists_ne_zero_of_lm_ne_zero hb₁0
          have hprop : ∃ c : K, b₂ = c • b₁ := ⟨b₂ u₀ / b₁ u₀, LinearMap.ext fun u => by
            have hdiff : u - (b₁ u / b₁ u₀) • u₀ ∈ LinearMap.ker b₁ := by
              simp [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu₀]
            have := this hdiff
            simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
            simp [this]; ring⟩
          obtain ⟨c, hc⟩ := hprop
          exact hnb c hc
        exact ⟨u, hu.1, hu.2⟩
      obtain ⟨u₁, h11, h21⟩ := hex_u1
      obtain ⟨u₂, h12, h22⟩ := hex_u2
      have hli_img : LinearIndependent K ![(C₁ + C₂) u₁, (C₁ + C₂) u₂] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          LinearMap.add_apply, hC₁_eq, hC₂_eq, h21, h12, zero_smul, add_zero, zero_add] at hg
        rw [smul_smul, smul_smul] at hg
        have h := Fintype.linearIndependent_iff.mp hwli ![g 0 * b₁ u₁, g 1 * b₂ u₂] (by
          simpa [Fin.sum_univ_two] using hg)
        intro i; fin_cases i
        · exact (mul_eq_zero.mp (h 0)).resolve_right h11
        · exact (mul_eq_zero.mp (h 1)).resolve_right h22
      have h2le : 2 ≤ finrank K (LinearMap.range (C₁ + C₂)) := by
        calc 2 = finrank K (Submodule.span K (Set.range ![(C₁ + C₂) u₁, (C₁ + C₂) u₂])) :=
                (finrank_span_eq_card hli_img).symm
          _ ≤ finrank K (LinearMap.range (C₁ + C₂)) :=
                Submodule.finrank_mono (Submodule.span_le.mpr fun _ ⟨k, hk⟩ => by
                  fin_cases k <;> exact hk ▸ ⟨_, rfl⟩)
      omega
    rcases hor with ⟨c, hbc⟩ | ⟨c, hwc⟩
    · -- Shared `b₁`: `w₁, w₂` independent, `B_Z(ker b₁)` kills `span {w₁, w₂}` (dim 2) ⇒ `z + 2 ≤ 9 + 1 = 10`!
      have hwli : LinearIndependent K ![w₁, w₂] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        by_contra hne; push Not at hne
        -- If `w₂ = d • w₁`, then `C₂ = (c*d) • C₁`, contradicting `hli`!
        obtain ⟨k, hk⟩ := hne
        have : g 0 • w₁ + g 1 • w₂ = 0 := by simpa [Fin.sum_univ_two] using hg
        by_cases hg1 : g 1 = 0
        · rw [hg1, zero_smul, add_zero] at this
          fin_cases k; exact hk ((smul_eq_zero.mp this).resolve_right hw₁0); exact hk hg1
        · have hw2 : w₂ = (-(g 1)⁻¹ * g 0) • w₁ := by
            have h1 : g 1 • w₂ = (-g 0) • w₁ :=
              (eq_neg_of_add_eq_zero_right this).trans (neg_smul _ _).symm
            have := congrArg ((g 1)⁻¹ • ·) h1
            simp only [smul_smul, inv_mul_cancel₀ hg1, one_smul] at this
            exact funext fun u => by
              have hu := congrFun this u
              simp only [Pi.smul_apply, smul_eq_mul] at hu ⊢
              linear_combination hu
          have hdep : (c * (-(g 1)⁻¹ * g 0)) • C₁ + (-1 : K) • C₂ = 0 := by
            ext u a; simp [hC₁_eq, hC₂_eq, hbc, hw2]; ring
          have := Fintype.linearIndependent_iff.mp hli ![c * (-(g 1)⁻¹ * g 0), -1]
            (by rw [Fin.sum_univ_two]; exact hdep) 1
          norm_num at this
      have hW_dim : finrank K (Submodule.span K (Set.range ![w₁, w₂])) = 2 :=
        finrank_span_eq_card hwli
      have hker_dim : finrank K (LinearMap.ker b₁) = 2 := by
        have hnull := LinearMap.finrank_range_add_finrank_ker b₁
        have hrng : finrank K (LinearMap.range b₁) = 1 :=
          le_antisymm ((Submodule.finrank_le _).trans (by simp [Module.finrank_self]))
            (let ⟨u, hu⟩ := exists_ne_zero_of_lm_ne_zero hb₁0;
              Module.finrank_pos_iff.mpr ⟨⟨⟨b₁ u, u, rfl⟩, 0, fun h => hu (congrArg Subtype.val h)⟩⟩)
        rw [hrng, Module.finrank_pi, Fintype.card_fin] at hnull; omega
      have hkill : ∀ (z : nd.Zsub) (v : Fin 3 → K), v ∈ LinearMap.ker b₁ →
          ∀ w ∈ Submodule.span K (Set.range ![w₁, w₂]), nd.Bt (by decide) z v *ᵥ w = 0 := by
        intro z v hv w hw
        refine Submodule.span_induction (p := fun w _ => nd.Bt (by decide) z v *ᵥ w = 0) ?_
          (Matrix.mulVec_zero _) (fun _ _ _ _ h1 h2 => by rw [Matrix.mulVec_add, h1, h2, add_zero])
          (fun t _ _ h1 => by rw [Matrix.mulVec_smul, h1, smul_zero]) hw
        rintro _ ⟨k, rfl⟩
        obtain ⟨u₀, hu₀⟩ := exists_ne_zero_of_lm_ne_zero hb₁0
        fin_cases k
        · have hs := nd.Tsub_joint_sym (by decide) (bR ⟨0, by omega⟩).property.1 z u₀ v
          change nd.Bt (by decide) z v *ᵥ C₁ u₀ = nd.Bt (by decide) z u₀ *ᵥ C₁ v at hs
          simp only [hC₁_eq, Matrix.mulVec_smul, show b₁ v = 0 from hv, zero_smul, Matrix.mulVec_zero] at hs
          exact (smul_eq_zero.mp hs).resolve_left hu₀
        · have hs := nd.Tsub_joint_sym (by decide) (bR ⟨1, by omega⟩).property.1 z u₀ v
          have hc0 : c ≠ 0 := fun hc => hC₂_ne (by ext u a; simp [hC₂_eq, hbc, hc])
          change nd.Bt (by decide) z v *ᵥ C₂ u₀ = nd.Bt (by decide) z u₀ *ᵥ C₂ v at hs
          simp only [hC₂_eq, hbc, LinearMap.smul_apply, show b₁ v = 0 from hv,
            Matrix.mulVec_smul, smul_eq_mul, mul_zero, zero_smul] at hs
          rw [Matrix.mulVec_zero] at hs
          exact (smul_eq_zero.mp hs).resolve_left (mul_ne_zero hc0 hu₀)
      have hg := nd.growth_annihilates (by decide) (by decide) hZne (LinearMap.ker b₁)
        (fun h => by rw [h, finrank_bot] at hker_dim; omega)
        (Submodule.span K (Set.range ![w₁, w₂])) hkill
      rw [hker_dim, hW_dim] at hg; omega
    · -- Shared `w₁`: `b₁, b₂` independent ⇒ `ker b₁ + ker b₂ = ⊤` ⇒ `w₁ ∈ S₀ = ⊥`!
      have hc0 : c ≠ 0 := fun hc => hC₂_ne (by ext u a; simp [hC₂_eq, hwc, hc])
      have hker_sup : LinearMap.ker b₁ ⊔ LinearMap.ker b₂ = ⊤ := by
        have hne : LinearMap.ker b₁ ≠ LinearMap.ker b₂ := by
          intro heq
          obtain ⟨u₀, hu₀⟩ := exists_ne_zero_of_lm_ne_zero hb₁0
          have hb_prop : b₂ = (b₂ u₀ / b₁ u₀) • b₁ := LinearMap.ext fun u => by
            have hd : u - (b₁ u / b₁ u₀) • u₀ ∈ LinearMap.ker b₁ := by
              simp [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu₀]
            rw [heq] at hd
            simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hd
            simp [hd]; ring
          have hdep : (-(b₂ u₀ / b₁ u₀) * c) • C₁ + (1 : K) • C₂ = 0 :=
            LinearMap.ext fun u => funext fun a => by
              have hbu : b₂ u = (b₂ u₀ / b₁ u₀) * b₁ u := LinearMap.congr_fun hb_prop u
              simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
                Pi.add_apply, Pi.smul_apply, Pi.zero_apply, hC₁_eq, hC₂_eq, hwc, hbu, smul_eq_mul]
              ring
          have := Fintype.linearIndependent_iff.mp hli ![-(b₂ u₀ / b₁ u₀) * c, 1]
            (by rw [Fin.sum_univ_two]; exact hdep) 1
          norm_num at this
        have hdim1 : finrank K (LinearMap.ker b₁) = 2 := by
          have hnull := LinearMap.finrank_range_add_finrank_ker b₁
          have hrng : finrank K (LinearMap.range b₁) = 1 :=
            le_antisymm ((Submodule.finrank_le _).trans (by simp [Module.finrank_self]))
              (let ⟨u, hu⟩ := exists_ne_zero_of_lm_ne_zero hb₁0;
                Module.finrank_pos_iff.mpr ⟨⟨⟨b₁ u, u, rfl⟩, 0, fun h => hu (congrArg Subtype.val h)⟩⟩)
          rw [hrng, Module.finrank_pi, Fintype.card_fin] at hnull; omega
        have hlt : LinearMap.ker b₁ < LinearMap.ker b₁ ⊔ LinearMap.ker b₂ := by
          refine lt_of_le_of_ne le_sup_left ?_
          intro heq
          have hle : LinearMap.ker b₂ ≤ LinearMap.ker b₁ := le_sup_right.trans heq.symm.le
          have hdim2 : finrank K (LinearMap.ker b₂) = 2 := by
            have hnull := LinearMap.finrank_range_add_finrank_ker b₂
            have hrng : finrank K (LinearMap.range b₂) = 1 :=
              le_antisymm ((Submodule.finrank_le _).trans (by simp [Module.finrank_self]))
                (let ⟨u, hu⟩ := exists_ne_zero_of_lm_ne_zero hb₂0;
                  Module.finrank_pos_iff.mpr ⟨⟨⟨b₂ u, u, rfl⟩, 0, fun h => hu (congrArg Subtype.val h)⟩⟩)
            rw [hrng, Module.finrank_pi, Fintype.card_fin] at hnull; omega
          exact hne (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
        apply Submodule.eq_top_of_finrank_eq
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := Submodule.finrank_le (LinearMap.ker b₁ ⊔ LinearMap.ker b₂)
        rw [Module.finrank_pi, Fintype.card_fin] at h2 ⊢; omega
      have hw1_S0 : w₁ ∈ nd.S0sub (by decide) := fun z v => by
        have hv : v ∈ LinearMap.ker b₁ ⊔ LinearMap.ker b₂ := by rw [hker_sup]; trivial
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
        rw [map_add, Matrix.add_mulVec]
        have h1 : nd.Bt (by decide) z v₁ *ᵥ w₁ = 0 := by
          obtain ⟨u₀, hu₀⟩ := exists_ne_zero_of_lm_ne_zero hb₁0
          have hs := nd.Tsub_joint_sym (by decide) (bR ⟨0, by omega⟩).property.1 z u₀ v₁
          change nd.Bt (by decide) z v₁ *ᵥ C₁ u₀ = nd.Bt (by decide) z u₀ *ᵥ C₁ v₁ at hs
          simp only [hC₁_eq, Matrix.mulVec_smul, show b₁ v₁ = 0 from hv₁, zero_smul, Matrix.mulVec_zero] at hs
          exact (smul_eq_zero.mp hs).resolve_left hu₀
        have h2 : nd.Bt (by decide) z v₂ *ᵥ w₁ = 0 := by
          obtain ⟨u₀, hu₀⟩ := exists_ne_zero_of_lm_ne_zero hb₂0
          have hs := nd.Tsub_joint_sym (by decide) (bR ⟨1, by omega⟩).property.1 z u₀ v₂
          change nd.Bt (by decide) z v₂ *ᵥ C₂ u₀ = nd.Bt (by decide) z u₀ *ᵥ C₂ v₂ at hs
          simp only [hC₂_eq, hwc, Matrix.mulVec_smul, show b₂ v₂ = 0 from hv₂, smul_smul, zero_mul, zero_smul] at hs
          rw [Matrix.mulVec_zero] at hs
          exact (smul_eq_zero.mp hs).resolve_left (mul_ne_zero hu₀ hc0)
        rw [h1, h2, add_zero]
      rw [hS0] at hw1_S0; exact hw₁0 hw1_S0
  -- Step 4: Take a complement `T'` of `R1` inside `T` (in flat coords to avoid `AddCommMonoid` diamond)!
  let eT := linMatEquiv K 3 5
  let T_flat : Submodule K (Fin 3 × Fin 5 → K) := nd.Tsub.map eT.toLinearMap
  let R1_flat : Submodule K (Fin 3 × Fin 5 → K) := R1.map eT.toLinearMap
  obtain ⟨T'_flat, hT'_flat⟩ := Submodule.exists_isCompl (R1_flat.comap T_flat.subtype)
  let Tsub' : Submodule K ((Fin 3 → K) →ₗ[K] (Fin 5 → K)) :=
    (T'_flat.map T_flat.subtype).map eT.symm.toLinearMap
  have hT'_inj : ∀ C ∈ Tsub', C ≠ 0 → Function.Injective C := by
    rintro _ ⟨_, ⟨⟨Cf, hCfT⟩, hmem, rfl⟩, rfl⟩ hC0
    let C := eT.symm Cf
    have hC : C ∈ nd.Tsub := by
      obtain ⟨C', hC'T, hC'eq⟩ := hCfT
      have : C = C' := by dsimp only [C]; rw [← hC'eq]; exact eT.symm_apply_apply C'
      exact this ▸ hC'T
    have hnot1 : ¬ finrank K (LinearMap.range C) ≤ 1 := by
      intro hle1
      have hmin : (⟨Cf, hCfT⟩ : T_flat) ∈ R1_flat.comap T_flat.subtype ⊓ T'_flat :=
        ⟨⟨C, ⟨hC, hle1⟩, eT.apply_symm_apply Cf⟩, hmem⟩
      rw [hT'_flat.inf_eq_bot] at hmin
      exact hC0 (by change eT.symm Cf = 0; rw [show Cf = 0 from congrArg Subtype.val hmin, map_zero])
    have hne2 : finrank K (LinearMap.range C) ≠ 2 := hno2 C hC
    have hle3 : finrank K (LinearMap.range C) ≤ 3 :=
      (LinearMap.finrank_range_le C).trans (by simp [Module.finrank_pi])
    have hr3 : finrank K (LinearMap.range C) = 3 := by omega
    have hnull := LinearMap.finrank_range_add_finrank_ker C
    rw [hr3, Module.finrank_pi, Fintype.card_fin] at hnull
    have hker0 : finrank K (LinearMap.ker C) = 0 := by omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
  have hT'_le : finrank K Tsub' ≤ 3 := inj_space_3_5_le_three Tsub' hT'_inj
  have hT'_eq : finrank K T'_flat = finrank K Tsub' := by
    rw [(Submodule.equivMapOfInjective eT.symm.toLinearMap eT.symm.injective _).finrank_eq.symm,
      (Submodule.equivMapOfInjective T_flat.subtype T_flat.subtype_injective T'_flat).finrank_eq]
  have hR1_eq : finrank K (R1_flat.comap T_flat.subtype) = finrank K R1 := by
    have heq : (R1_flat.comap T_flat.subtype).map T_flat.subtype = R1_flat := by
      ext Cf; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
      refine ⟨fun ⟨_, h, he⟩ => he ▸ h, fun ⟨C, hC, hCe⟩ =>
        ⟨⟨Cf, ⟨C, hC.1, hCe⟩⟩, ⟨C, hC, hCe⟩, rfl⟩⟩
    rw [(Submodule.equivMapOfInjective T_flat.subtype T_flat.subtype_injective _).finrank_eq, heq]
    exact (eT.submoduleMap R1).finrank_eq.symm
  have hT_eq : finrank K T_flat = finrank K nd.Tsub := (eT.submoduleMap nd.Tsub).finrank_eq.symm
  have hadd := Submodule.finrank_add_eq_of_isCompl hT'_flat
  omega

/-- If `p = 3, f = 3, s = 5, z ≥ 9` and `dim S₀ ≥ 1`, then `finrank T ≤ 5` (over `IsAlgClosed K`). -/
theorem finrank_T_le_five_of_S0_ne_bot [IsAlgClosed K]
    (nd : NormAlgData K 3 3 5 r)
    (hz : 9 ≤ finrank K nd.Zsub)
    (hS0 : nd.S0sub (by decide) ≠ ⊥) :
    finrank K nd.Tsub ≤ 5 := by
  have hZne : nd.Zsub ≠ ⊥ := fun h => by rw [h, finrank_bot] at hz; omega
  have hS0_le : finrank K (nd.S0sub (by decide)) ≤ 1 := by
    have hg := nd.growth_S0 (by decide) (by decide) hZne; omega
  have hS0_dim : finrank K (nd.S0sub (by decide)) = 1 := by
    have hpos : 0 < finrank K (nd.S0sub (by decide)) :=
      Module.finrank_pos_iff.mpr (let ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0;
        ⟨⟨⟨w, hw⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩)
    omega
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (nd.S0sub (by decide))
  have hW_dim : finrank K W = 4 := by
    have := Submodule.finrank_add_eq_of_isCompl hW
    rw [hS0_dim, Module.finrank_pi, Fintype.card_fin] at this; omega
  let eW := Submodule.prodEquivOfIsCompl (nd.S0sub (by decide)) W hW
  let e4 : W ≃ₗ[K] (Fin 4 → K) := (Module.finBasis K W).equivFun.trans
    (LinearEquiv.funCongrLeft K K (finCongr hW_dim.symm))
  let proj : (Fin 5 → K) →ₗ[K] (Fin 4 → K) :=
    e4.toLinearMap.comp ((LinearMap.snd K _ W).comp eW.symm.toLinearMap)
  let Φ : nd.Tsub →ₗ[K] ((Fin 3 → K) →ₗ[K] (Fin 4 → K)) := {
    toFun := fun C => proj.comp C.val
    map_add' := fun _ _ => by ext u j; simp
    map_smul' := fun _ _ => by ext u j; simp
  }
  -- `ker Φ ⊆ Hom(K³, S₀)` has dim `≤ 3 * 1 = 3`!
  have hker_le : finrank K (LinearMap.ker Φ) ≤ 3 := by
    let toK : LinearMap.ker Φ →ₗ[K] ((Fin 3 → K) →ₗ[K] nd.S0sub (by decide)) := {
      toFun := fun C => {
        toFun := fun u => ⟨C.val.val u, by
          have hp0 : proj (C.val.val u) = 0 := LinearMap.congr_fun C.property u
          have hsnd : (eW.symm (C.val.val u)).2 = 0 := e4.injective (by simpa [proj] using hp0)
          have h1 : C.val.val u = (eW.symm (C.val.val u)).1.val + (eW.symm (C.val.val u)).2.val :=
            (eW.apply_symm_apply _).symm
          rw [h1, hsnd, ZeroMemClass.coe_zero, add_zero]
          exact (eW.symm (C.val.val u)).1.property⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      }
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
    }
    have hinj : Function.Injective toK := fun C₁ C₂ h => Subtype.ext (Subtype.ext (LinearMap.ext fun u =>
      congrArg Subtype.val (LinearMap.congr_fun h u)))
    calc finrank K (LinearMap.ker Φ)
        ≤ finrank K ((Fin 3 → K) →ₗ[K] nd.S0sub (by decide)) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = finrank K (Fin 3 → K) * finrank K (nd.S0sub (by decide)) := Module.finrank_linearMap K K _ _
      _ = 3 := by rw [Module.finrank_pi, Fintype.card_fin, hS0_dim]
  -- Every nonzero map in `range Φ` is injective `3 → 4`, so `finrank (range Φ) ≤ 2`!
  have hrng_inj : ∀ g ∈ LinearMap.range Φ, g ≠ 0 → Function.Injective g := by
    rintro _ ⟨⟨C, hC⟩, rfl⟩ hg0
    by_contra hni
    rw [← LinearMap.ker_eq_bot] at hni
    let g := proj.comp C
    have hker_ne : LinearMap.ker g ≠ ⊥ := hni
    have hker_pos : 1 ≤ finrank K (LinearMap.ker g) :=
      Module.finrank_pos_iff.mpr (let ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne;
        ⟨⟨⟨v, hv⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩)
    let Wkill : Submodule K (Fin 5 → K) := nd.S0sub (by decide) ⊔ LinearMap.range C
    have hdim_Wkill : finrank K Wkill = 1 + finrank K (LinearMap.range g) := by
      have : Wkill.map proj = LinearMap.range g := by
        ext x; constructor
        · rintro ⟨_, hw, rfl⟩
          obtain ⟨s₀, hs₀, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
          have hs0_p : proj s₀ = 0 := by
            have : eW.symm s₀ = (⟨s₀, hs₀⟩, 0) :=
              eW.symm_apply_eq.mpr (by change s₀ = s₀ + 0; simp)
            simp [proj, this]
          exact ⟨u, by simp [g, map_add, hs0_p]⟩
        · rintro ⟨u, rfl⟩
          exact ⟨C u, Submodule.mem_sup_right ⟨u, rfl⟩, rfl⟩
      have hker_p : LinearMap.ker proj = nd.S0sub (by decide) := by
        ext w; constructor
        · intro hw
          have hsnd : (eW.symm w).2 = 0 := e4.injective (by simpa [proj] using hw)
          have h1 : w = (eW.symm w).1.val + (eW.symm w).2.val := (eW.apply_symm_apply _).symm
          rw [h1, hsnd, ZeroMemClass.coe_zero, add_zero]; exact (eW.symm w).1.property
        · intro hw
          have : eW.symm w = (⟨w, hw⟩, 0) :=
            eW.symm_apply_eq.mpr (by change w = w + 0; simp)
          simp [proj, this]
      have hnull := LinearMap.finrank_range_add_finrank_ker (proj.comp Wkill.subtype)
      have hk_eq : finrank K (LinearMap.ker (proj.comp Wkill.subtype)) = 1 := by
        have hm : (LinearMap.ker (proj.comp Wkill.subtype)).map Wkill.subtype = nd.S0sub (by decide) := by
          ext w; constructor
          · rintro ⟨⟨w, _⟩, hw, rfl⟩; change w ∈ LinearMap.ker proj at hw; rwa [hker_p] at hw
          · intro hw; exact ⟨⟨w, Submodule.mem_sup_left hw⟩, by change w ∈ LinearMap.ker proj; rwa [hker_p], rfl⟩
        rw [(Submodule.equivMapOfInjective Wkill.subtype Wkill.subtype_injective _).finrank_eq, hm, hS0_dim]
      have hr_eq : LinearMap.range (proj.comp Wkill.subtype) = Wkill.map proj := by
        ext x; simp [Submodule.mem_map]
      rw [hr_eq, this, hk_eq] at hnull; omega
    have hkill : ∀ (z : nd.Zsub) (v : Fin 3 → K), v ∈ LinearMap.ker g →
        ∀ w ∈ Wkill, nd.Bt (by decide) z v *ᵥ w = 0 := by
      intro z v hv w hw
      obtain ⟨s₀, hs₀, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
      rw [Matrix.mulVec_add, hs₀ z v, zero_add, nd.Tsub_joint_sym (by decide) hC z u v]
      have hCv : C v ∈ nd.S0sub (by decide) := by
        have hsnd : (eW.symm (C v)).2 = 0 := e4.injective (by simpa [proj, g] using hv)
        have h1 : C v = (eW.symm (C v)).1.val + (eW.symm (C v)).2.val := (eW.apply_symm_apply _).symm
        rw [h1, hsnd, ZeroMemClass.coe_zero, add_zero]; exact (eW.symm (C v)).1.property
      exact hCv z u
    have hg_bd := nd.growth_annihilates (by decide) (by decide) hZne (LinearMap.ker g) hker_ne Wkill hkill
    have hnull_g := LinearMap.finrank_range_add_finrank_ker g
    rw [Module.finrank_pi, Fintype.card_fin] at hnull_g
    have hrg_pos : 1 ≤ finrank K (LinearMap.range g) := by
      obtain ⟨u, hu⟩ : ∃ u, g u ≠ 0 := by
        by_contra h; push Not at h; exact hg0 (LinearMap.ext h)
      exact Module.finrank_pos_iff.mpr ⟨⟨⟨g u, u, rfl⟩, 0, fun h => hu (congrArg Subtype.val h)⟩⟩
    rw [hdim_Wkill] at hg_bd; omega
  have hrng_le : finrank K (LinearMap.range Φ) ≤ 2 := inj_space_3_4_le_two (LinearMap.range Φ) hrng_inj
  let eT := linMatEquiv K 3 5
  let eH := linMatEquiv K 3 4
  let T' : Submodule K (Fin 3 × Fin 5 → K) := nd.Tsub.map eT.toLinearMap
  let Φ' : T' →ₗ[K] (Fin 3 × Fin 4 → K) :=
    eH.toLinearMap.comp (Φ.comp (eT.submoduleMap nd.Tsub).symm.toLinearMap)
  have hker' : finrank K (LinearMap.ker Φ') = finrank K (LinearMap.ker Φ) := by
    have heq : (LinearMap.ker Φ').map (eT.submoduleMap nd.Tsub).symm.toLinearMap = LinearMap.ker Φ := by
      ext C; constructor
      · rintro ⟨C', hC', rfl⟩
        change eH (Φ ((eT.submoduleMap nd.Tsub).symm C')) = 0 at hC'
        exact eH.injective (by simpa using hC')
      · intro hC
        exact ⟨eT.submoduleMap nd.Tsub C, by
          change eH (Φ ((eT.submoduleMap nd.Tsub).symm (eT.submoduleMap nd.Tsub C))) = 0
          rw [(eT.submoduleMap nd.Tsub).symm_apply_apply, show Φ C = 0 from hC, map_zero],
          (eT.submoduleMap nd.Tsub).symm_apply_apply C⟩
    rw [← heq]
    exact (Submodule.equivMapOfInjective _ (eT.submoduleMap nd.Tsub).symm.injective _).finrank_eq
  have hrng' : finrank K (LinearMap.range Φ') = finrank K (LinearMap.range Φ) := by
    have heq : (LinearMap.range Φ).map eH.toLinearMap = LinearMap.range Φ' := by
      ext x; constructor
      · rintro ⟨_, ⟨C, rfl⟩, rfl⟩
        refine ⟨eT.submoduleMap nd.Tsub C, ?_⟩
        change eH (Φ ((eT.submoduleMap nd.Tsub).symm (eT.submoduleMap nd.Tsub C))) = eH (Φ C)
        rw [(eT.submoduleMap nd.Tsub).symm_apply_apply]
      · rintro ⟨C', rfl⟩
        exact ⟨Φ ((eT.submoduleMap nd.Tsub).symm C'), ⟨_, rfl⟩, rfl⟩
    rw [← heq]
    exact (Submodule.equivMapOfInjective eH.toLinearMap eH.injective _).finrank_eq.symm
  have hnull := LinearMap.finrank_range_add_finrank_ker Φ'
  rw [hrng', hker', (eT.submoduleMap nd.Tsub).finrank_eq.symm] at hnull
  omega

/-- **`z = 9` contradiction** for `⟨3, 4, 5⟩` at `r ≤ 38` (over `IsAlgClosed K`):
`d = 5, e = 7, z = 9, S₀ = ⊥` ⇒ `dim T(u) = 5 ∀ u ≠ 0` ⇒ all nonzero `J ∈ L` injective `3 → 5`
⇒ `ℓ ≤ 3` ⇒ `ℓ = 3, dim L(u) = 3, B_Z(u) = F ⊗ L(u)` ⇒ `cubic_pencil_singular` on `ker(m_i)`
⇒ `∀ i, rank (V_i) ≤ 1` ⇒ `split_flattening`: `60 ≤ 38`, contradiction! -/
theorem z_eq_nine_contra [IsAlgClosed K]
    (nd : NormAlgData K 3 3 5 r) (hr : r ≤ 38)
    (hz : finrank K nd.Zsub = 9) (he : finrank K nd.Tsub = 7) : False := by
  have hZne : nd.Zsub ≠ ⊥ := fun h => by rw [h, finrank_bot] at hz; omega
  -- Step 1: `dim T(u) = 5` for every `0 ≠ u ∈ K³`!
  have hTu : ∀ u : Fin 3 → K, u ≠ 0 → finrank K (nd.Tsub.map (LinearMap.applyₗ u)) = 5 := by
    intro u hu
    have hp := nd.phys_bound (by decide) (by decide) u hu
    have hle : finrank K (nd.Tsub.map (LinearMap.applyₗ u)) ≤ 5 :=
      (Submodule.finrank_le _).trans (by simp)
    omega
  -- Step 2: every nonzero `J ∈ L` is injective `3 → 5`!
  have hL_inj : ∀ J ∈ nd.Lsub (by decide), J ≠ 0 → Function.Injective J := by
    intro J hJ hJ0
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra hu0
    -- Symmetry: `∀ C ∈ T, ∀ v ∈ K³, C(u) ⬝ᵥ J(v) = C(v) ⬝ᵥ J(u) = 0`!
    have hsym : ∀ C ∈ nd.Tsub, ∀ v : Fin 3 → K, C u ⬝ᵥ J v = C v ⬝ᵥ J u := fun C hC v => by
      refine Submodule.span_induction (p := fun J _ => C u ⬝ᵥ J v = C v ⬝ᵥ J u) ?_
        (by simp) (fun _ _ _ _ h1 h2 => by simp [dotProduct_add, h1, h2])
        (fun c _ _ h1 => by simp [dotProduct_smul, h1]) hJ
      rintro _ ⟨z, θ, rfl⟩
      have hs := nd.Tsub_joint_sym (by decide) hC z u v
      have hdot : ∀ (x y : Fin 3 → K), C x ⬝ᵥ ((nd.Bt (by decide) z y)ᵀ *ᵥ θ) =
          θ ⬝ᵥ (nd.Bt (by decide) z y *ᵥ C x) := fun x y => by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      change C u ⬝ᵥ ((nd.Bt (by decide) z v)ᵀ *ᵥ θ) = C v ⬝ᵥ ((nd.Bt (by decide) z u)ᵀ *ᵥ θ)
      rw [hdot u v, hdot v u, hs]
    have hJu : J u = 0 := hu
    have hJv0 : ∀ v : Fin 3 → K, J v = 0 := fun v => by
      have hperp : ∀ w ∈ nd.Tsub.map (LinearMap.applyₗ u), w ⬝ᵥ J v = 0 := by
        rintro _ ⟨C, hC, rfl⟩
        rw [show LinearMap.applyₗ u C = C u from rfl, hsym C hC v, hJu, dotProduct_zero]
      have htop : nd.Tsub.map (LinearMap.applyₗ u) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simp [hTu u hu0])
      ext a; have := hperp (Pi.single a 1) (by rw [htop]; trivial)
      simpa [dotProduct, Pi.single_apply] using this
    exact hJ0 (LinearMap.ext hJv0)
  -- Step 3: `finrank L ≤ 3`, and `9 = z ≤ 3 * dim L(u) ≤ 3 * finrank L ≤ 9`!
  have hL_le3 : finrank K (nd.Lsub (by decide)) ≤ 3 := inj_space_3_5_le_three _ hL_inj
  have hLu_eq3 : ∀ u : Fin 3 → K, u ≠ 0 →
      finrank K ((nd.Lsub (by decide)).map (LinearMap.applyₗ u)) = 3 := by
    intro u hu
    have h1 := nd.finrank_Zsub_le_mul_Lu (by decide) u hu
    have h2 : finrank K ((nd.Lsub (by decide)).map (LinearMap.applyₗ u)) ≤
        finrank K (nd.Lsub (by decide)) := Submodule.finrank_map_le _ _
    omega
  have hL_eq3 : finrank K (nd.Lsub (by decide)) = 3 := by
    have := hLu_eq3 (Pi.single 0 1) (fun h => by have := congrFun h 0; simp at this)
    have h2 := Submodule.finrank_map_le (LinearMap.applyₗ (Pi.single 0 (1 : K))) (nd.Lsub (by decide))
    omega
  -- Step 4: for every `i : Fin r`, `(nd.alg.V i * Fmat nd.t).rank ≤ 1`!
  have hVF_le1 : ∀ i : Fin r, (nd.alg.V i * Fmat nd.t).rank ≤ 1 := by
    intro i
    let Mi : (Fin 3 → K) →ₗ[K] K := (LinearMap.proj i).comp nd.mVec
    have hMi_surj : Mi nd.u₀ = 1 := nd.one_eq i
    have hker_dim : finrank K (LinearMap.ker Mi) = 2 := by
      have hnull := LinearMap.finrank_range_add_finrank_ker Mi
      have hrng : finrank K (LinearMap.range Mi) = 1 :=
        le_antisymm ((Submodule.finrank_le _).trans (by simp [Module.finrank_self]))
          (Module.finrank_pos_iff.mpr ⟨⟨⟨Mi nd.u₀, nd.u₀, rfl⟩, 0, fun h => by
            have := congrArg Subtype.val h; dsimp at this; rw [hMi_surj] at this; exact one_ne_zero this⟩⟩)
      rw [hrng, Module.finrank_pi, Fintype.card_fin] at hnull; omega
    -- For every `0 ≠ u ∈ ker Mi`, `im (V_i * Fmat t) ⊆ L(u)^⊥` (which has dim `5 - 3 = 2`)!
    let VFi := nd.alg.V i * Fmat nd.t
    have him_perp : ∀ u ∈ LinearMap.ker Mi, u ≠ 0 →
        ∀ c : Fin 3, ∀ ℓ ∈ (nd.Lsub (by decide)).map (LinearMap.applyₗ u),
          ℓ ⬝ᵥ VFi.col c = 0 := by
      intro u hu hu0 c ℓ hℓ
      let Lu := (nd.Lsub (by decide)).map (LinearMap.applyₗ u)
      -- Since `dim Z = 9 = 3 * dim Lu`, `B_Z(u) = F ⊗ Lu`!
      let φu : nd.Zsub →ₗ[K] (Fin 3 → Lu) := {
        toFun := fun z c' => ⟨(nd.Bt (by decide) z u)ᵀ *ᵥ Pi.single c' 1,
          ⟨_, Submodule.subset_span ⟨z, Pi.single c' 1, rfl⟩, rfl⟩⟩
        map_add' := fun z₁ z₂ => funext fun c' => Subtype.ext (funext fun a => by
          have hB : nd.Bt (by decide) (z₁ + z₂) u = nd.Bt (by decide) z₁ u + nd.Bt (by decide) z₂ u :=
            nd.betaFMap_injective (by decide) (by
              rw [nd.betaFMap_Bt, map_add, nd.betaFMap_Bt, nd.betaFMap_Bt, Submodule.coe_add, mul_add])
          change (((nd.Bt (by decide) (z₁ + z₂)) u)ᵀ *ᵥ Pi.single c' 1) a =
            (((nd.Bt (by decide) z₁) u)ᵀ *ᵥ Pi.single c' 1) a + (((nd.Bt (by decide) z₂) u)ᵀ *ᵥ Pi.single c' 1) a
          rw [hB, Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply])
        map_smul' := fun c z => funext fun c' => Subtype.ext (funext fun a => by
          have hB : nd.Bt (by decide) (c • z) u = c • nd.Bt (by decide) z u :=
            nd.betaFMap_injective (by decide) (by
              rw [nd.betaFMap_Bt, map_smul, nd.betaFMap_Bt, Submodule.coe_smul_of_tower, mul_smul_comm])
          change (((nd.Bt (by decide) (c • z)) u)ᵀ *ᵥ Pi.single c' 1) a =
            c * (((nd.Bt (by decide) z) u)ᵀ *ᵥ Pi.single c' 1) a
          rw [hB, Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul])
      }
      have hφu_inj : Function.Injective φu := fun z₁ z₂ h => Subtype.ext (by
        have hB : nd.Bt (by decide) z₁ u = nd.Bt (by decide) z₂ u := by
          ext c' a
          have := congrFun (congrArg Subtype.val (congrFun h c')) a
          simpa [φu, Matrix.mulVec, dotProduct, Pi.single_apply] using this
        have hmul : nd.mVec u * (z₁.val - z₂.val) = 0 := by
          rw [mul_sub, ← nd.betaFMap_Bt (by decide) z₁ u, ← nd.betaFMap_Bt (by decide) z₂ u, hB, sub_self]
        have hne : nd.mVec u ≠ 0 := fun h0 => hu0 (nd.mVec_injective (by decide) (by simpa using h0))
        exact sub_eq_zero.mp ((nd.no_zp_M_Z (by decide) _ ⟨u, rfl⟩ _
          (nd.Zsub.sub_mem z₁.property z₂.property) hmul).resolve_left hne))
      have hφu_surj : Function.Surjective φu :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
          rw [hz, Module.finrank_pi_fintype]; simp [Finset.sum_const, show finrank K ↥Lu = 3 from hLu_eq3 u hu0])).mp hφu_inj
      obtain ⟨z, hz_eq⟩ := hφu_surj (Pi.single c ⟨ℓ, hℓ⟩)
      have hB_eq : nd.Bt (by decide) z u = Matrix.of fun c' a => if c' = c then ℓ a else 0 := by
        ext c' a
        have := congrFun (congrArg Subtype.val (congrFun hz_eq c')) a
        by_cases hcc : c' = c <;> simp [φu, hcc, Matrix.mulVec, dotProduct, Pi.single_apply] at this ⊢ <;> exact this
      have htr0 : nd.betaFMap (nd.Bt (by decide) z u) i = 0 := by
        rw [nd.betaFMap_Bt (by decide) z u]; exact mul_eq_zero_of_left hu _
      rw [nd.betaFMap_apply, hB_eq] at htr0
      have : (VFi * Matrix.of fun c' a => if c' = c then ℓ a else 0).trace = ℓ ⬝ᵥ VFi.col c := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_zero,
          dotProduct, Matrix.col_apply]
        calc ∑ a, ∑ c', (if c' = c then VFi a c' * ℓ a else 0)
            = ∑ a, VFi a c * ℓ a := Finset.sum_congr rfl fun a _ => by simp
          _ = ∑ a, ℓ a * VFi a c := Finset.sum_congr rfl fun a _ => mul_comm _ _
      exact this ▸ htr0
    -- `VFi.rank ≤ 2` immediately (since `im VFi ⊆ L(u)^⊥`, dim `2`)!
    have hVFi_le2 : VFi.rank ≤ 2 := by
      obtain ⟨u₁, hu₁, hu₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker Mi)
        (fun h => by rw [h, finrank_bot] at hker_dim; omega)
      have hsub : Submodule.span K (Set.range VFi.col) ≤
          perp ((nd.Lsub (by decide)).map (LinearMap.applyₗ u₁)) :=
        Submodule.span_le.mpr fun _ hmem => by
          obtain ⟨c, rfl⟩ := hmem
          intro ℓ hℓ; rw [dotProduct_comm]; exact him_perp u₁ hu₁ hu₁0 c ℓ hℓ
      have hp_dim := finrank_add_finrank_perp ((nd.Lsub (by decide)).map (LinearMap.applyₗ u₁))
      rw [hLu_eq3 u₁ hu₁0, Fintype.card_fin] at hp_dim
      rw [Matrix.rank_eq_finrank_span_cols]
      exact (Submodule.finrank_mono hsub).trans (by omega)
    by_contra hgt1
    have hVFi_eq2 : VFi.rank = 2 := by
      have h1 : VFi.rank ≤ 2 := hVFi_le2
      have h2 : ¬ VFi.rank ≤ 1 := hgt1
      omega
    -- Then `L(u) = W_i := (col VFi)^⊥` (fixed 3-plane!) for EVERY `0 ≠ u ∈ ker Mi`!
    let Wi := perp (Submodule.span K (Set.range VFi.col))
    have hWi_dim : finrank K Wi = 3 := by
      have hp_dim := finrank_add_finrank_perp (Submodule.span K (Set.range VFi.col))
      have hrank_eq : finrank K (Submodule.span K (Set.range VFi.col)) = 2 :=
        (Matrix.rank_eq_finrank_span_cols VFi).symm.trans hVFi_eq2
      rw [hrank_eq, Fintype.card_fin] at hp_dim; dsimp only [Wi]; omega
    have hLu_eq_Wi : ∀ u ∈ LinearMap.ker Mi, u ≠ 0 →
        (nd.Lsub (by decide)).map (LinearMap.applyₗ u) = Wi := fun u hu hu0 =>
      Submodule.eq_of_le_of_finrank_eq
        (fun ℓ hℓ v hv => Submodule.span_induction (p := fun v _ => ℓ ⬝ᵥ v = 0)
          (fun _ hmem => by obtain ⟨c, hc⟩ := hmem; exact hc ▸ him_perp u hu hu0 c ℓ hℓ) (dotProduct_zero ℓ)
          (fun _ _ _ _ h1 h2 => by rw [dotProduct_add, h1, h2, add_zero])
          (fun t _ _ h1 => by rw [dotProduct_smul, h1, smul_zero]) hv)
        (by rw [hLu_eq3 u hu0, hWi_dim])
    -- Pick bases of `L`, `ker Mi`, `Wi` and apply `cubic_pencil_singular`!
    let eL := linMatEquiv K 3 5
    let L' : Submodule K (Fin 3 × Fin 5 → K) := (nd.Lsub (by decide)).map eL.toLinearMap
    have hL'_dim : finrank K L' = finrank K (nd.Lsub (by decide)) :=
      (eL.submoduleMap (nd.Lsub (by decide))).finrank_eq.symm
    let bL' := Module.finBasis K L'
    let bL (k : Fin (finrank K (nd.Lsub (by decide)))) : nd.Lsub (by decide) :=
      (eL.submoduleMap (nd.Lsub (by decide))).symm (bL' (finCongr hL'_dim.symm k))
    let bK := Module.finBasis K (LinearMap.ker Mi)
    let eWi : Wi ≃ₗ[K] (Fin 3 → K) := (Module.finBasis K Wi).equivFun.trans
      (LinearEquiv.funCongrLeft K K (finCongr hWi_dim.symm))
    let J (m : Fin 3) : (Fin 2 → K) →ₗ[K] (Fin 3 → K) := {
      toFun := fun x =>
        let u : Fin 3 → K := x 0 • (bK ⟨0, by omega⟩).val + x 1 • (bK ⟨1, by omega⟩).val
        have hu_ker : u ∈ LinearMap.ker Mi :=
          (LinearMap.ker Mi).add_mem ((LinearMap.ker Mi).smul_mem _ (bK ⟨0, by omega⟩).property)
            ((LinearMap.ker Mi).smul_mem _ (bK ⟨1, by omega⟩).property)
        have hmem : (bL ⟨m.val, by omega⟩).val u ∈ Wi := by
          by_cases hu0 : u = 0
          · simp [hu0, Wi.zero_mem]
          · rw [← hLu_eq_Wi u hu_ker hu0]; exact ⟨_, (bL ⟨m.val, by omega⟩).property, rfl⟩
        eWi ⟨(bL ⟨m.val, by omega⟩).val u, hmem⟩
      map_add' := fun x₁ x₂ => by
        apply eWi.symm.injective; simp only [map_add, eWi.symm_apply_apply]
        apply Subtype.ext; simp [add_smul, map_add]; abel
      map_smul' := fun c x => by
        apply eWi.symm.injective; simp only [map_smul, eWi.symm_apply_apply]
        apply Subtype.ext; simp [mul_smul, smul_add, map_smul]
    }
    obtain ⟨x, hx0, hdep⟩ := cubic_pencil_singular J
    let u : Fin 3 → K := x 0 • (bK ⟨0, by omega⟩).val + x 1 • (bK ⟨1, by omega⟩).val
    have hu0 : u ≠ 0 := fun h0 => by
      have hli : LinearIndependent K (fun k : Fin 2 => bK ⟨k.val, by omega⟩) :=
        bK.linearIndependent.comp (fun k : Fin 2 => ⟨k.val, by omega⟩)
          (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
      exact hx0 (funext (Fintype.linearIndependent_iff.mp hli x (Subtype.ext (by
        simpa [u, Fin.sum_univ_two] using h0))))
    have hli_Lu : LinearIndependent K (fun m : Fin 3 => (bL ⟨m.val, by omega⟩).val u) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      let f : (Fin 3 → K) →ₗ[K] (Fin 5 → K) := ∑ m : Fin 3, g m • (bL ⟨m.val, by omega⟩).val
      have hf_mem : f ∈ nd.Lsub (by decide) :=
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (bL ⟨m.val, by omega⟩).property
      have hfu : f u = 0 := by simpa [f] using hg
      have hf0 : f = 0 := by
        by_contra hne
        exact hu0 (hL_inj f hf_mem hne (by rw [hfu, map_zero]))
      have hgf' : ∑ m : Fin 3, g m • bL' (finCongr hL'_dim.symm ⟨m.val, by omega⟩) = 0 :=
        Subtype.ext (by
          have hmap := congrArg eL hf0
          rw [map_zero] at hmap
          simpa [f, bL, map_sum, map_smul] using hmap)
      exact Fintype.linearIndependent_iff.mp
        (bL'.linearIndependent.comp (fun m : Fin 3 => finCongr hL'_dim.symm ⟨m.val, by omega⟩)
          (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))) g hgf'
    apply hdep; rw [Fintype.linearIndependent_iff]; intro g hg
    have hg' : ∑ m : Fin 3, g m • (bL ⟨m.val, by omega⟩).val u = 0 := by
      have := congrArg (fun v => (eWi.symm v).val) hg
      simpa [J, map_sum, map_smul, u] using this
    exact Fintype.linearIndependent_iff.mp hli_Lu g hg'
  -- Step 5: by `nd.rank_F`, `rank (V_i) ≤ 1` for ALL `i`, contradicting `split_flattening` (`60 ≤ r ≤ 38`)!
  have hV_le1 : ∀ i : Fin r, (nd.alg.V i).rank ≤ 1 := fun i => by
    have h1 := nd.rank_F i
    have h2 := hVF_le1 i
    omega
  have hsp := nd.alg.split_flattening
  have hsum_le : ∑ i : Fin r, (nd.alg.V i).rank ≤ r :=
    (Finset.sum_le_sum fun i _ => hV_le1 i).trans (by simp)
  omega

end NormAlgData

end MM345
