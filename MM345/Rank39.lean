module

public import MM345.Symmetrizer
public import YangBounds.C425End

@[expose] public section

/-!
# Main Theorem: `R_K(⟨3, 4, 5⟩) ≥ 39` for every field `K` (arbitrary characteristic)

First machine-checked Lean 4 proof of `R_K(⟨3, 4, 5⟩) ≥ 39` over every field `K`
(including characteristic `2`), improving `leaps-in-bounds`'s `lb = 34` (Bläser 1999) by `+5`.

Prior art disclosure:
- Uses `YangBounds.C425.n425_rank_ge_final : 32 ≤ YangBounds.tensorRank K 4 2 5`
  from `Justus42/matmul-rank-n2m` (commit `16e2a5a5cad8e26c9f3200e93440660c2e119ca3`).
- Follows the conductor / symmetrizer framework of Peng–Wu
  (`zxcipo753/all-field-matmul-lower-bounds`, 2026) and Lovitz–Petrov (2023).
- Acknowledges unverified prose drafts in `Justus42/matmul-rank-n2m/erkundung/`
  (`n43m-n53m-alle-m`, `plus-zwei-ohne-geometrie`, Dec 17–18, 2026).

No `sorry`, no custom axioms, no `native_decide`.
-/

namespace MM345

open Module YangBounds

universe u

/-- Convert `32 ≤ tensorRank K 4 2 5` (`YangBounds.C425.n425_rank_ge_final`) to
`32 ≤ r'` for any `TraceAlg K 2 4 5 r'` via `.transp.rotate`. -/
theorem traceAlg_245_ge_32 {K : Type u} [Field K] {r' : ℕ}
    (h : Nonempty (TraceAlg K 2 4 5 r')) : 32 ≤ r' := by
  obtain ⟨alg⟩ := h
  -- `⟨2, 4, 5⟩.transp = ⟨5, 4, 2⟩`, `.rotate = ⟨4, 2, 5⟩`!
  have h425 : Nonempty (BilinearAlgorithm K 4 2 5 r') := ⟨alg.transp.rotate.toBilinear⟩
  have hle : tensorRank K 4 2 5 ≤ r' := YangBounds.tensorRank_le h425.some
  exact (YangBounds.C425.n425_rank_ge_final K).trans hle

/-- Case elimination over any algebraically closed field `K` (any characteristic):
no `TraceAlg K 3 4 5 r` exists for `r ≤ 38`. -/
theorem no_traceAlg_345_le_38 {K : Type u} [Field K] [IsAlgClosed K] {r : ℕ}
    (alg : TraceAlg K 3 4 5 r) (hr : r ≤ 38) : False := by
  obtain ⟨r0, ⟨alg0, hr0, hnz⟩⟩ := alg.removeZero
  have hr0_le : r0 ≤ 38 := hr0.trans hr
  obtain ⟨nd⟩ := exists_normAlgData alg0 hnz
  let d := finrank K nd.Dsub
  let e := finrank K nd.Esub
  let z := finrank K nd.Zsub
  let l := finrank K (nd.Lsub (by decide))
  have hd_le_e : d ≤ e := Submodule.finrank_mono nd.Dsub_le_Esub
  have he_eq_T : finrank K nd.Tsub = e := nd.finrank_Tsub_eq_Esub
  -- `lem:two`: `14 ≤ d + z`
  have htwo : 14 ≤ d + z := by
    have := nd.two_conductor_bound (by decide) (by decide)
    omega
  -- `eq:phys`: `e ≤ 7`
  have hphys : e ≤ 7 := by
    let u0 : Fin 3 → K := Pi.single 0 1
    have hu0 : u0 ≠ 0 := fun h => by have := congrFun h 0; simp [u0] at this
    have hp := nd.phys_bound (by decide) (by decide) u0 hu0
    have hle5 : finrank K (nd.Tsub.map (LinearMap.applyₗ u0)) ≤ 5 :=
      (Submodule.finrank_le _).trans (by simp)
    omega
  -- `eq:phys2`: `3 * l - l / 3 ≤ 18`, hence `l ≤ 6`
  have hphys2 : l ≤ 6 := by
    have := nd.phys2_bound (by decide)
    omega
  -- `lem:growth`: `z ≠ 0 → z ≤ 13`
  have hz_le13 : z ≤ 13 := by
    by_cases hZ : nd.Zsub = ⊥
    · have hz0 : z = 0 := by show finrank K nd.Zsub = 0; rw [hZ, finrank_bot]
      omega
    · have := nd.growth_M_Z (by decide) (by decide) hZ
      omega
  -- `lem:component`: `2 ≤ d → d + 2 ≤ e`
  have hcomp : 2 ≤ d → d + 2 ≤ e := fun hd2 =>
    component_growth nd hr0_le (fun _ h => traceAlg_245_ge_32 h) hd2
  -- Case split on `z`!
  by_cases hz8 : z ≤ 8
  · have hd6 : 6 ≤ d := by omega
    have := hcomp (by omega); omega
  by_cases hz9 : z = 9
  · have hd5 : 5 ≤ d := by omega
    have he7 : e = 7 := by have := hcomp (by omega); omega
    have hZne : nd.Zsub ≠ ⊥ := fun h => by
      have : z = 0 := by show finrank K nd.Zsub = 0; rw [h, finrank_bot]
      omega
    by_cases hS0 : nd.S0sub (by decide) = ⊥
    · exact nd.z_eq_nine_contra hr0_le hz9 (by rw [he_eq_T, he7])
    · have hT5 := nd.finrank_T_le_five_of_S0_ne_bot (by omega) hS0
      omega
  by_cases hz10 : z = 10
  · have hd4 : 4 ≤ d := by omega
    have he6 : 6 ≤ e := by have := hcomp (by omega); omega
    by_cases hS0 : nd.S0sub (by decide) = ⊥
    · have hT4 := nd.finrank_T_le_four_of_z_ge_ten (by omega) hS0
      omega
    · have hT5 := nd.finrank_T_le_five_of_S0_ne_bot (by omega) hS0
      omega
  by_cases hz11 : z = 11
  · have hd3 : 3 ≤ d := by omega
    have he5 : 5 ≤ e := by have := hcomp (by omega); omega
    have hZne : nd.Zsub ≠ ⊥ := fun h => by
      have : z = 0 := by show finrank K nd.Zsub = 0; rw [h, finrank_bot]
      omega
    have hS0 : nd.S0sub (by decide) = ⊥ := by
      by_contra hne
      have hpos : 1 ≤ finrank K (nd.S0sub (by decide)) :=
        Module.finrank_pos_iff.mpr (let ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne;
          ⟨⟨⟨w, hw⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩)
      have hg := nd.growth_S0 (by decide) (by decide) hZne
      omega
    have hT4 := nd.finrank_T_le_four_of_z_ge_ten (by omega) hS0
    omega
  by_cases hz12 : z = 12
  · have hd2 : 2 ≤ d := by omega
    have he4 : 4 ≤ e := by have := hcomp hd2; omega
    have hZne : nd.Zsub ≠ ⊥ := fun h => by
      have : z = 0 := by show finrank K nd.Zsub = 0; rw [h, finrank_bot]
      omega
    have hS0 : nd.S0sub (by decide) = ⊥ := by
      by_contra hne
      have hpos : 1 ≤ finrank K (nd.S0sub (by decide)) :=
        Module.finrank_pos_iff.mpr (let ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne;
          ⟨⟨⟨w, hw⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩)
      have hg := nd.growth_S0 (by decide) (by decide) hZne
      omega
    have hT4 := nd.finrank_T_le_four_of_z_ge_ten (by omega) hS0
    -- For `z = 12`, every nonzero `C ∈ T` is injective (`rank ≤ 2` violates `eq:kernel`: `12 + 1 > 12`!),
    -- so `e ≤ 3 < 4` by `inj_space_3_5_le_three`!
    have hT_inj : ∀ C ∈ nd.Tsub, C ≠ 0 → Function.Injective C := fun C hC hC0 => by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
      by_contra hv0
      have hker_ne : LinearMap.ker C ≠ ⊥ := fun h => hv0 (by rw [h] at hv; exact hv)
      have hker_pos : 1 ≤ finrank K (LinearMap.ker C) :=
        Module.finrank_pos_iff.mpr ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
      have hg := nd.sym_kernel_bound (by decide) (by decide) hZne hC hker_ne
      have hrng_pos : 1 ≤ finrank K (LinearMap.range C) := by
        obtain ⟨u, hu⟩ : ∃ u, C u ≠ 0 := by
          by_contra h; push Not at h; exact hC0 (LinearMap.ext h)
        exact Module.finrank_pos_iff.mpr ⟨⟨⟨C u, u, rfl⟩, 0, fun h => hu (congrArg Subtype.val h)⟩⟩
      have hnull := LinearMap.finrank_range_add_finrank_ker C
      rw [Module.finrank_pi, Fintype.card_fin] at hnull
      omega
    have hT_le3 := inj_space_3_5_le_three nd.Tsub hT_inj
    omega
  · -- Remaining case: `z = 13`!
    have hz13 : z = 13 := by omega
    have hLu5 : ∀ u : Fin 3 → K, u ≠ 0 →
        finrank K ((nd.Lsub (by decide)).map (LinearMap.applyₗ u)) = 5 := fun u hu => by
      have h1 := nd.finrank_Zsub_le_mul_Lu (by decide) u hu
      have h2 : finrank K ((nd.Lsub (by decide)).map (LinearMap.applyₗ u)) ≤ 5 :=
        (Submodule.finrank_le _).trans (by simp)
      omega
    have hl7 : 7 ≤ l := surj_dim_ge_seven (nd.Lsub (by decide)) hLu5
    omega

/-- **Main Theorem**: `R_K(⟨3, 4, 5⟩) ≥ 39` over every field `K` (any characteristic, incl. char 2). -/
theorem rank_three_four_five_ge_39 (K : Type u) [Field K] :
    39 ≤ YangBounds.tensorRank K 3 4 5 := by
  by_contra hlt
  let r := YangBounds.tensorRank K 3 4 5
  have hr : r ≤ 38 := by omega
  obtain ⟨alg⟩ := YangBounds.tensorRank_attained (K := K) (n := 3) (l := 4) (m := 5)
  let trAlg : TraceAlg (AlgebraicClosure K) 3 4 5 r :=
    (TraceAlg.ofBilinear alg).mapRing (algebraMap K (AlgebraicClosure K))
  exact no_traceAlg_345_le_38 trAlg hr

end MM345
