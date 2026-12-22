module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.N4Defect

@[expose] public section

/-!
# `⟨4,2,m⟩`, `m ≥ 10`: the general coupling bound (Lemma 1), the image line (Line) and the
exclusion of `δ = 1`, abstract form

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the general coupling bound (Lemma 1), the image line and the exclusion of `δ =
1` in abstract form; also used by `PlusOneLast.lean`. Needed for the end theorems
`yang_plus_one_all`, `stapleton_plus_one_all`, `plus_one_bundle`, `rank_four_two_five_eq_32`
(`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-n4/N4Relation.lean` (stage 4 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Source: `erkundung/n2n/chatgpt-moonshot-n4-alle-m.md`, §2 (Lemma 1, (SSk), (SSj)), §3 second
step ((Var) for one direction) and §4 ((Line), (Sat), the change of basis `x₃ ↦ x₂ + λx₃`,
(Inv) and `U_* ⊆ M`), with the reading `erkundung/n2n/gegenlesung-n4-alle-m.md`.

## Setting

A family `f_1, f_2, f_3 : U → Q` (Lean: `f 0, f 1, f 2`) and maps `G_1, G_2, G_3 : D → U` with
the coupling (C) `f_i G_j = f_j G_i`. As in stages 2 and 3: `I = im f_1`, `N = ker f_1`,
`f̄_i = quotF f (i − 2)` (`f_i` modulo `I`), `M = mSpace f = ker f̄_2 ∩ ker f̄_3`,
`t = tRank f`, `q = qRank f`, `l = rk L`, `h = rk H`, `δ = sCore f`, and
`U_* = ∑_j G_j(D)`, `p_* = dim U_*`.

## Main results

* `range_G_zero_le_mSpace`: `G_1(D) ⊆ M`.
* `coupling_bound` (Lemma 1): `p_* + 2q ≤ 3t + dim U`, i.e. `2q ≤ 3t + k − p_*`, for every
  quotient dimension `k = dim U`. The proof is the relation-space argument of the prose,
  written without the quotient `V = U/M`: the space `R = {(v, w) : f̄_3 v = f̄_2 w} ⊆ U²` has
  dimension `2k − q`, the sum `P_1 + P_2` of its two coordinate projections has dimension at
  most `k + 3t − 2q`, and it contains `U_*`.
* `coupling_bound_star` ((SSk) together with (S_t), (1) and `l = ρ + q`):
  `p_* + 2ρ + 2δ ≤ 3·0 + t + k + 6`, i.e. `t ≥ 2ρ + 2δ − k + p_* − 6`.
* `rank_G_zero_bound` (the step behind (Var)): `rk G_1 + p_* + 2ρ ≤ 2k + 6`. With
  `k = ρ` and `p_* ≥ 5` this is `rk G_1 ≤ 1`.
* `comap_le_mSpace_of_sCore_eq_one` (Line): for `δ = 1`, `f_1⁻¹(f_2(N) + f_3(N)) ⊆ M`, for
  either size of `N`; this is `T ⊆ K_C` in the prose's block notation.
* `map_mSpace_le` (Inv): if `dim M = dim N + 1`, `f_1⁻¹(S) ⊆ M` for `S = f_2(N) + f_3(N)`,
  `dim S = 1`, `dim N ≥ 2`, and `g = a f_2 + b f_3`, `(a, b) ≠ 0`, has `rk gq ≥ dim U − dim M`,
  then `g(M) ⊆ f_1(M)`.
* `delta_one_false` (§4 as a whole): over an infinite field, with maximal `rk f_1`, common
  kernel `0`, `δ = 1`, `h ≤ l + 3` and `p_* ≥ 5`: contradiction.

## Blocks, coordinate-free

The prose chooses `U = P ⊕ N_U`, `Q = I ⊕ Q'`. As in stage 3, no complements are chosen:
* `T = im B_2 + im B_3 ⊆ P` corresponds to `S = f_2(N) + f_3(N) ⊆ I`, of dimension `δ`;
* `K_C = ker C_2 ∩ ker C_3 ⊆ P` corresponds to `f_1(M) ⊆ I`, and `M = N_U ⊕ K_C` becomes
  `N ⊆ M`, `dim M = dim N + dim f_1(M)`;
* `T ⊆ K_C` becomes `f_1⁻¹(S) ⊆ M`, and `K_C = T` becomes `M = f_1⁻¹(S)`;
* `A_i(T) ⊆ T` and `f_i(M) ⊆ f_1(T)` become `f_i(M) ⊆ f_1(M)`;
* the change of basis `x₃ ↦ x₂ + λx₃` becomes the choice of two independent combinations
  `g = a f_2 + b f_3` of maximal rank modulo `I`.
-/

namespace YangBounds
namespace N4

open Module YangN4Haupt
open YangN4Lemma13 (quotF)
open Lemma13Prime (sCore)

universe u v w x

/-! ## Lemma 1 -/

section Coupling

variable {K : Type u} [Field K] {U : Type v} [AddCommGroup U] [Module K U]
  {Q : Type w} [AddCommGroup Q] [Module K Q] {Dv : Type x} [AddCommGroup Dv] [Module K Dv]
  (f : Fin 3 → U →ₗ[K] Q) (G : Fin 3 → Dv →ₗ[K] U)
  (hC : ∀ i j y, f i (G j y) = f j (G i y))
include hC

/-- **`G_1(D) ⊆ M`** (prose §3.3, abstract): from `f_i G_1 = f_1 G_i`. -/
theorem range_G_zero_le_mSpace : LinearMap.range (G 0) ≤ mSpace f := by
  rintro _ ⟨y, rfl⟩
  simp only [mSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro j
  show (LinearMap.range (f 0)).mkQ (f j.succ (G 0 y)) = 0
  rw [hC, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨_, rfl⟩

variable [FiniteDimensional K U] [FiniteDimensional K Q]

omit [FiniteDimensional K Q] in
/-- **Lemma 1** (Moonshot §2): for every quotient dimension `k = dim U`,
`p_* + 2q ≤ 3t + k`, with `p_* = dim ∑_j G_j(D)`. -/
theorem coupling_bound :
    finrank K (⨆ j, LinearMap.range (G j) : Submodule K U) + 2 * qRank f ≤ 3 * tRank f + finrank K U := by
  classical
  set I := LinearMap.range (f 0)
  let Ψ : U × U →ₗ[K] Q ⧸ I := (quotF f 1).coprod (-(quotF f 0))
  set R := LinearMap.ker Ψ with hRdef
  have hΨ : LinearMap.range Ψ = LinearMap.range (sumMap (quotF f)) := by
    rw [LinearMap.range_coprod, LinearMap.range_neg, range_sumMap_two, sup_comm]
  have hR : finrank K R + qRank f = 2 * finrank K U := by
    have h : finrank K (LinearMap.range Ψ) + finrank K R = finrank K (U × U) :=
      LinearMap.finrank_range_add_finrank_ker Ψ
    rw [Module.finrank_prod] at h
    have hq : finrank K (LinearMap.range Ψ) = qRank f := by rw [hΨ]; rfl
    omega
  have hM := tRank_add_finrank_mSpace f
  have hmemR : ∀ v w : U, (v, w) ∈ R ↔ quotF f 1 v = quotF f 0 w := by
    intro v w
    simp only [hRdef, LinearMap.mem_ker, Ψ, LinearMap.coprod_apply, LinearMap.neg_apply]
    rw [← sub_eq_add_neg, sub_eq_zero]
  have hMker : ∀ v ∈ mSpace f, quotF f 0 v = 0 ∧ quotF f 1 v = 0 := by
    intro v hv
    simp only [mSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv
    exact ⟨hv 0, hv 1⟩
  set P1 := R.map (LinearMap.fst K U U)
  set P2 := R.map (LinearMap.snd K U U)
  have h1 : finrank K P1 + finrank K (mSpace f) ≤ finrank K R := by
    have h : finrank K P1 + finrank K (R ⊓ LinearMap.ker (LinearMap.fst K U U) :
        Submodule K (U × U)) = finrank K R :=
      YangN4Lemma13.finrank_map_add_finrank_inf_ker (LinearMap.fst K U U) R
    have hle : (mSpace f).map (LinearMap.inr K U U) ≤ R ⊓ LinearMap.ker (LinearMap.fst K U U) := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨(hmemR 0 v).mpr ?_, by simp⟩
      rw [(hMker v hv).1, map_zero]
    have h' := Submodule.finrank_mono hle
    rw [← (Submodule.equivMapOfInjective _ LinearMap.inr_injective (mSpace f)).finrank_eq] at h'
    omega
  have h2 : finrank K P2 + finrank K (mSpace f) ≤ finrank K R := by
    have h : finrank K P2 + finrank K (R ⊓ LinearMap.ker (LinearMap.snd K U U) :
        Submodule K (U × U)) = finrank K R :=
      YangN4Lemma13.finrank_map_add_finrank_inf_ker (LinearMap.snd K U U) R
    have hle : (mSpace f).map (LinearMap.inl K U U) ≤ R ⊓ LinearMap.ker (LinearMap.snd K U U) := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨(hmemR v 0).mpr ?_, by simp⟩
      rw [(hMker v hv).2, map_zero]
    have h' := Submodule.finrank_mono hle
    rw [← (Submodule.equivMapOfInjective _ LinearMap.inl_injective (mSpace f)).finrank_eq] at h'
    omega
  have hM1 : mSpace f ≤ P1 := fun v hv =>
    ⟨(v, 0), (hmemR v 0).mpr (by rw [(hMker v hv).2, map_zero]), rfl⟩
  have hM2 : mSpace f ≤ P2 := fun v hv =>
    ⟨(0, v), (hmemR 0 v).mpr (by rw [(hMker v hv).1, map_zero]), rfl⟩
  have h12 : finrank K (mSpace f) ≤ finrank K (P1 ⊓ P2 : Submodule K U) :=
    Submodule.finrank_mono (le_inf hM1 hM2)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq P1 P2
  have hpair : ∀ y, (G 1 y, G 2 y) ∈ R := fun y => by
    rw [hmemR]
    show (LinearMap.range (f 0)).mkQ (f 2 (G 1 y)) = (LinearMap.range (f 0)).mkQ (f 1 (G 2 y))
    rw [hC]
  have hU : (⨆ j, LinearMap.range (G j) : Submodule K U) ≤ P1 ⊔ P2 := by
    refine iSup_le fun j => ?_
    fin_cases j
    · exact ((range_G_zero_le_mSpace f G hC).trans hM1).trans le_sup_left
    · rintro _ ⟨y, rfl⟩
      exact Submodule.mem_sup_left ⟨_, hpair y, rfl⟩
    · rintro _ ⟨y, rfl⟩
      exact Submodule.mem_sup_right ⟨_, hpair y, rfl⟩
  have hU' := Submodule.finrank_mono hU
  omega

/-- **(SSk) with (S_t), (1) and `l = ρ + q`** (Moonshot §2): if `h ≤ l + 3`, then
`p_* + 2ρ + 2δ ≤ t + k + 6`, i.e. `t ≥ 2ρ + 2δ − k + p_* − 6`, and `q + 3 ≥ ρ + δ + t`
(Qlo). -/
theorem coupling_bound_star
    (hh : finrank K (LinearMap.range (skewExt (sumMap f))) ≤
      finrank K (LinearMap.range (sumMap f)) + 3) :
    finrank K (⨆ j, LinearMap.range (G j) : Submodule K U) + 2 * finrank K (LinearMap.range (f 0)) +
        2 * sCore f ≤ tRank f + finrank K U + 6 ∧
      finrank K (LinearMap.range (f 0)) + sCore f + tRank f ≤ qRank f + 3 := by
  have h1 := coupling_bound f G hC
  have h2 := star_bound f
  have h3 := finrank_range_sumMap_eq f
  omega

/-- **One direction of (Var)** (Moonshot §3, second step): if `h ≤ l + 3`, then
`rk G_1 + p_* + 2ρ ≤ 2k + 6`. -/
theorem rank_G_zero_bound
    (hh : finrank K (LinearMap.range (skewExt (sumMap f))) ≤
      finrank K (LinearMap.range (sumMap f)) + 3) :
    finrank K (LinearMap.range (G 0)) + finrank K (⨆ j, LinearMap.range (G j) : Submodule K U) +
        2 * finrank K (LinearMap.range (f 0)) ≤ 2 * finrank K U + 6 := by
  have h1 := (coupling_bound_star f G hC hh).1
  have h2 := Submodule.finrank_mono (range_G_zero_le_mSpace f G hC)
  have h3 := tRank_add_finrank_mSpace f
  omega

end Coupling

/-! ## The image line (Line) -/

section Line

variable {K : Type u} [Field K] {U : Type v} [AddCommGroup U] [Module K U]
  {Q : Type w} [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
  {f : Fin 3 → U →ₗ[K] Q}

/-- The subspace `S = f_2(N) + f_3(N)` whose dimension is `δ`. -/
noncomputable def sSpace (f : Fin 3 → U →ₗ[K] Q) : Submodule K Q :=
  ⨆ j : Fin 2, (LinearMap.ker (f 0)).map (f j.succ)

omit [FiniteDimensional K Q] in
theorem sSpace_eq (f : Fin 3 → U →ₗ[K] Q) :
    sSpace f = (LinearMap.ker (f 0)).map (f 1) ⊔ (LinearMap.ker (f 0)).map (f 2) :=
  iSup_fin_two _

/-- **(Line)** (Moonshot §4.1, Lemma 2): for `δ = 1`, `f_1⁻¹(f_2(N) + f_3(N)) ⊆ M`, whatever
the dimension of `N`. Uses `C_i B_i = 0` and, when one of `f_2(N)`, `f_3(N)` is zero,
(MPmix). -/
theorem comap_le_mSpace_of_sCore_eq_one
    (hCB : ∀ (j : Fin 2) (n p : U), f 0 n = 0 → f 0 p = f j.succ n →
      f j.succ p ∈ LinearMap.range (f 0))
    (hmix : ∀ n p₂ p₃ : U, f 0 n = 0 → f 0 p₂ = f 1 n → f 0 p₃ = f 2 n →
      f 1 p₃ + f 2 p₂ ∈ LinearMap.range (f 0))
    (hδ : sCore f = 1) : (sSpace f).comap (f 0) ≤ mSpace f := by
  set N := LinearMap.ker (f 0)
  set S₁ := N.map (f 1)
  set S₂ := N.map (f 2)
  have hS : sSpace f = S₁ ⊔ S₂ := sSpace_eq f
  have hdim : finrank K (sSpace f) = 1 := hδ
  -- membership in `M`
  have hM : ∀ p, f 1 p ∈ LinearMap.range (f 0) → f 2 p ∈ LinearMap.range (f 0) →
      p ∈ mSpace f := by
    intro p h1 h2
    simp only [mSpace, Submodule.mem_iInf, LinearMap.mem_ker]
    intro j
    fin_cases j
    · exact (Submodule.Quotient.mk_eq_zero _).mpr h1
    · exact (Submodule.Quotient.mk_eq_zero _).mpr h2
  -- a nonzero `S_i` is all of `S`
  have hfull : ∀ T : Submodule K Q, T ≤ sSpace f → T ≠ ⊥ → T = sSpace f := by
    intro T hT hne
    refine Submodule.eq_of_le_of_finrank_le hT ?_
    rw [hdim]
    exact Submodule.one_le_finrank_iff.mpr hne
  intro p hp
  rw [Submodule.mem_comap] at hp
  by_cases h₁ : S₁ = ⊥
  · -- `S = S₂`, `f_1 p = f_3 n`
    have hS2 : sSpace f = S₂ := by rw [hS, h₁, bot_sup_eq]
    rw [hS2] at hp
    obtain ⟨n, hn, hnp⟩ := hp
    have hn' : f 0 n = 0 := hn
    have h1n : f 1 n = 0 := by
      have : f 1 n ∈ S₁ := ⟨n, hn, rfl⟩
      rwa [h₁, Submodule.mem_bot] at this
    have hmx := hmix n 0 p hn' (by rw [map_zero, h1n]) hnp.symm
    rw [map_zero, add_zero] at hmx
    exact hM p hmx (hCB 1 n p hn' hnp.symm)
  · by_cases h₂ : S₂ = ⊥
    · have hS1 : sSpace f = S₁ := by rw [hS, h₂, sup_bot_eq]
      rw [hS1] at hp
      obtain ⟨n, hn, hnp⟩ := hp
      have hn' : f 0 n = 0 := hn
      have h2n : f 2 n = 0 := by
        have : f 2 n ∈ S₂ := ⟨n, hn, rfl⟩
        rwa [h₂, Submodule.mem_bot] at this
      have hmx := hmix n p 0 hn' hnp.symm (by rw [map_zero, h2n])
      rw [map_zero, zero_add] at hmx
      exact hM p (hCB 0 n p hn' hnp.symm) hmx
    · have e1 := hfull S₁ (hS ▸ le_sup_left) h₁
      have e2 := hfull S₂ (hS ▸ le_sup_right) h₂
      have hp1 := hp
      rw [← e1] at hp1
      rw [← e2] at hp
      obtain ⟨n, hn, hnp⟩ := hp1
      obtain ⟨n', hn'', hnp'⟩ := hp
      exact hM p (hCB 0 n p hn hnp.symm) (hCB 1 n' p hn'' hnp'.symm)

end Line

/-! ## The invariance (Inv) and `δ = 1` -/

section DeltaOne

variable {K : Type u} [Field K] {U : Type v} [AddCommGroup U] [Module K U]
  {Q : Type w} [AddCommGroup Q] [Module K Q] [FiniteDimensional K U] [FiniteDimensional K Q]
  {f : Fin 3 → U →ₗ[K] Q}

omit [FiniteDimensional K U] [FiniteDimensional K Q] in
/-- `g = a f_2 + b f_3` modulo `I`. -/
theorem mkQ_comb (a b : K) :
    (LinearMap.range (f 0)).mkQ ∘ₗ (a • f 1 + b • f 2) = a • quotF f 0 + b • quotF f 1 := by
  refine LinearMap.ext fun p => ?_
  simp [quotF]

/-- If `(a, b) ≠ 0` and `g = a f_2 + b f_3` vanishes on `N`, then `dim N ≤ dim S`: one of
`f_2`, `f_3` is injective on `N` (the common kernel is `0`). -/
theorem finrank_ker_le_sSpace (hker : kerD f = ⊥) {a b : K} (hab : a ≠ 0 ∨ b ≠ 0)
    (hg : ∀ n, f 0 n = 0 → a • f 1 n + b • f 2 n = 0) :
    finrank K (LinearMap.ker (f 0)) ≤ finrank K (sSpace f) := by
  set N := LinearMap.ker (f 0)
  have hzero : ∀ n, f 0 n = 0 → f 1 n = 0 → f 2 n = 0 → n = 0 := by
    intro n h0 h1 h2
    have : n ∈ kerD f := mem_kerD.mpr fun i => by fin_cases i <;> assumption
    rwa [hker, Submodule.mem_bot] at this
  -- an index `i ∈ {1, 2}` with `f_i` injective on `N`
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, N ⊓ LinearMap.ker (f i.succ) = ⊥ := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
      refine ⟨1, eq_bot_iff.mpr fun n ⟨hn, h2⟩ => ?_⟩
      have h2' : f 2 n = 0 := h2
      have h1 : f 1 n = 0 := by
        have := hg n hn
        rw [hb, zero_smul, add_zero] at this
        exact (smul_eq_zero.mp this).resolve_left ha
      exact (Submodule.mem_bot K).mpr (hzero n hn h1 h2')
    · refine ⟨0, eq_bot_iff.mpr fun n ⟨hn, h1⟩ => ?_⟩
      have h1' : f 1 n = 0 := h1
      have h2 : f 2 n = 0 := by
        have := hg n hn
        rw [h1', smul_zero, zero_add] at this
        exact (smul_eq_zero.mp this).resolve_left hb
      exact (Submodule.mem_bot K).mpr (hzero n hn h1' h2)
  have h := YangN4Lemma13.finrank_map_add_finrank_inf_ker (f i.succ) N
  rw [hi, finrank_bot] at h
  have hle : N.map (f i.succ) ≤ sSpace f :=
    le_iSup (fun j : Fin 2 => N.map (f j.succ)) i
  have := Submodule.finrank_mono hle
  omega

variable [Infinite K] (hmax : ∀ γ, rkComb f γ ≤ finrank K (LinearMap.range (f 0)))
include hmax

omit [FiniteDimensional K U] [FiniteDimensional K Q] [Infinite K] hmax in
theorem sum_three_smul (a b : K) : (∑ i, (![0, a, b] : Fin 3 → K) i • f i) = a • f 1 + b • f 2 := by
  simp [Fin.sum_univ_three]

/-- **(Inv)** (Moonshot §4.3): let `S = f_2(N) + f_3(N)` have dimension one, `dim N ≥ 2`, the
common kernel be `0`, and `M = f_1⁻¹(S)`. If `g = a f_2 + b f_3`, `(a, b) ≠ 0`, has
`dim ker gq ≤ dim M`, then `g(M) ⊆ f_1(M)`. The prose: after the change of basis both `B_i` are
onto `T` and `ker C_i = T`, and `C_i A_i B_i = 0` gives `A_i(T) ⊆ T`. -/
theorem map_mSpace_le (hker : kerD f = ⊥) (hδ : sCore f = 1)
    (hN : 2 ≤ finrank K (LinearMap.ker (f 0)))
    (hMS : mSpace f = (sSpace f).comap (f 0)) {a b : K} (hab : a ≠ 0 ∨ b ≠ 0)
    (hrk : finrank K U ≤ finrank K (LinearMap.range (a • quotF f 0 + b • quotF f 1)) +
      finrank K (mSpace f)) :
    (mSpace f).map (a • f 1 + b • f 2) ≤ (mSpace f).map (f 0) := by
  set g := a • f 1 + b • f 2 with hgdef
  set gq := a • quotF f 0 + b • quotF f 1
  have hγ := sum_three_smul (f := f) a b
  -- `ker gq = M`
  have hMg : mSpace f ≤ LinearMap.ker gq := by
    intro v hv
    simp only [mSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv
    simp [gq, hv 0, hv 1]
  have hkerg : LinearMap.ker gq = mSpace f := by
    have h := LinearMap.finrank_range_add_finrank_ker gq
    exact (Submodule.eq_of_le_of_finrank_le hMg (by omega)).symm
  have hgq : ∀ p, g p ∈ LinearMap.range (f 0) → p ∈ mSpace f := by
    intro p hp
    rw [← hkerg, LinearMap.mem_ker]
    show (a • quotF f 0 + b • quotF f 1) p = 0
    rw [← mkQ_comb]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hp
  -- `S ⊆ g(N)`
  have hgN : (LinearMap.ker (f 0)).map g ≤ sSpace f := by
    rintro _ ⟨n, hn, rfl⟩
    rw [sSpace_eq]
    simp only [hgdef, LinearMap.add_apply, LinearMap.smul_apply]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ a ⟨n, hn, rfl⟩)
      (Submodule.smul_mem _ b ⟨n, hn, rfl⟩)
  have hSg : sSpace f ≤ (LinearMap.ker (f 0)).map g := by
    have hdim : finrank K (sSpace f) = 1 := hδ
    have hne : (LinearMap.ker (f 0)).map g ≠ ⊥ := by
      intro hbot
      have := finrank_ker_le_sSpace hker hab fun n hn => by
        have : g n ∈ (LinearMap.ker (f 0)).map g := ⟨n, hn, rfl⟩
        rw [hbot, Submodule.mem_bot] at this
        simpa [hgdef] using this
      omega
    refine (Submodule.eq_of_le_of_finrank_le hgN ?_).ge
    rw [hdim]
    exact Submodule.one_le_finrank_iff.mpr hne
  -- the chain `n ↦ x ↦ p'`
  rintro _ ⟨x, hx, rfl⟩
  have hx' : f 0 x ∈ sSpace f := by rw [hMS] at hx; exact hx
  obtain ⟨n, hn, hnx⟩ := hSg hx'
  have hn' : f 0 n = 0 := hn
  have hCB := mp_CB hmax ![0, a, b] hn' (p := x) (by rw [hγ, hnx])
  rw [hγ] at hCB
  obtain ⟨p', hp'⟩ := hCB
  have hCAB := mp_CAB hmax ![0, a, b] hn' (p := x) (p' := p') (by rw [hγ, hnx])
    (by rw [hγ, hp'])
  rw [hγ] at hCAB
  exact ⟨p', hgq p' hCAB, hp'⟩

omit [FiniteDimensional K Q] hmax in
/-- Over an infinite field, `rk (T + cS) ≥ rk T` for some `c ≠ 0` (the change of basis
`x₃ ↦ x₂ + λx₃` keeps the rank of `C_2`). -/
theorem exists_smul_rank_ge {W : Type w} [AddCommGroup W] [Module K W]
    (T S : U →ₗ[K] W) : ∃ c : K, c ≠ 0 ∧
      finrank K (LinearMap.range T) ≤ finrank K (LinearMap.range (T + c • S)) := by
  obtain ⟨c, hc⟩ := ((finite_finrank_range_lt T S).union
    (Set.finite_singleton (0 : K))).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    not_or, not_lt] at hc
  exact ⟨c, hc.2, hc.1⟩

/-- **The exclusion of `δ = 1`** (Moonshot §4): over an infinite field, for a family with
maximal `rk f_1`, common kernel `0`, `δ = 1` and `h ≤ l + 3`, and maps `G_j` with (C), the
span `U_* = ∑_j G_j(D)` has dimension at most `3`; so `p_* ≥ 5` is impossible. -/
theorem delta_one_false {Dv : Type x} [AddCommGroup Dv] [Module K Dv] (G : Fin 3 → Dv →ₗ[K] U)
    (hC : ∀ i j y, f i (G j y) = f j (G i y)) (hker : kerD f = ⊥) (hδ : sCore f = 1)
    (hh : finrank K (LinearMap.range (skewExt (sumMap f))) ≤
      finrank K (LinearMap.range (sumMap f)) + 3)
    (hp : 5 ≤ finrank K (⨆ j, LinearMap.range (G j) : Submodule K U)) : False := by
  classical
  have hZ := mp_hZ hmax
  have hCB := mp_hCB hmax
  have hmix : ∀ n p₂ p₃ : U, f 0 n = 0 → f 0 p₂ = f 1 n → f 0 p₃ = f 2 n →
      f 1 p₃ + f 2 p₂ ∈ LinearMap.range (f 0) := fun _ _ _ hn hp₂ hp₃ =>
    mp_mix hmax 1 2 hn hp₂ hp₃
  -- the numbers
  have hrn := LinearMap.finrank_range_add_finrank_ker (f 0)
  have hj : finrank K (LinearMap.ker (f 0)) ≤ 2 := by
    have h := finrank_ker_le f
    rw [hker, finrank_bot, hδ] at h
    omega
  have hSI : sSpace f ≤ LinearMap.range (f 0) := iSup_le hZ
  have hcomap : finrank K ((sSpace f).comap (f 0)) = finrank K (LinearMap.ker (f 0)) + 1 := by
    rw [finrank_comap_of_le_range (f 0) hSI]
    have h1 : finrank K (sSpace f) = 1 := hδ
    rw [h1]
  have hline := comap_le_mSpace_of_sCore_eq_one hCB hmix hδ
  have hline' := Submodule.finrank_mono hline
  have hM := tRank_add_finrank_mSpace f
  have hst := coupling_bound_star f G hC hh
  have hc1 := coupling_bound f G hC
  -- (Sat): `dim N = 2`, `dim M = 3`, `q = 2ρ − 3`
  have hN2 : finrank K (LinearMap.ker (f 0)) = 2 := by omega
  have hMdim : finrank K (mSpace f) = finrank K (LinearMap.ker (f 0)) + 1 := by omega
  have hMS : mSpace f = (sSpace f).comap (f 0) :=
    (Submodule.eq_of_le_of_finrank_le hline (by omega)).symm
  -- each `f̄_i` has rank at most `k − dim M`, and one of them has exactly that rank
  have hker_i : ∀ i : Fin 2, mSpace f ≤ LinearMap.ker (quotF f i) := fun i =>
    iInf_le (fun j => LinearMap.ker (quotF f j)) i
  have hrk_i : ∀ i : Fin 2, finrank K (LinearMap.range (quotF f i)) + finrank K (mSpace f) ≤
      finrank K U := fun i => by
    have h := LinearMap.finrank_range_add_finrank_ker (quotF f i)
    have := Submodule.finrank_mono (hker_i i)
    omega
  have hq : qRank f ≤ finrank K (LinearMap.range (quotF f 0)) +
      finrank K (LinearMap.range (quotF f 1)) := by
    rw [qRank, range_sumMap_two]
    exact Submodule.finrank_add_le_finrank_add_finrank _ _
  have hr0 := hrk_i 0
  have hr1 := hrk_i 1
  -- two independent combinations `g` with `rk gq = k − dim M`
  have hmaps : (mSpace f).map (f 1) ≤ (mSpace f).map (f 0) ∧
      (mSpace f).map (f 2) ≤ (mSpace f).map (f 0) := by
    by_cases h0 : finrank K U ≤ finrank K (LinearMap.range (quotF f 0)) + finrank K (mSpace f)
    · -- `g₁ = f_2`, `g₂ = f_2 + c f_3`
      obtain ⟨c, hc0, hc1⟩ := exists_smul_rank_ge (quotF f 0) (quotF f 1)
      have e1 := map_mSpace_le hmax hker hδ (by omega) hMS (a := 1) (b := 0)
        (Or.inl one_ne_zero) (by rw [one_smul, zero_smul, add_zero]; exact h0)
      have e2 := map_mSpace_le hmax hker hδ (by omega) hMS (a := 1) (b := c)
        (Or.inl one_ne_zero) (by rw [one_smul]; omega)
      simp only [one_smul, zero_smul, add_zero] at e1 e2
      refine ⟨e1, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      have h1 : f 1 v ∈ (mSpace f).map (f 0) := e1 ⟨v, hv, rfl⟩
      have h2 : f 1 v + c • f 2 v ∈ (mSpace f).map (f 0) := e2 ⟨v, hv, rfl⟩
      have h3 : c • f 2 v ∈ (mSpace f).map (f 0) := by
        have := Submodule.sub_mem _ h2 h1
        rwa [add_sub_cancel_left] at this
      have := Submodule.smul_mem _ c⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
    · -- `g₁ = f_3`, `g₂ = c f_2 + f_3`
      have h0' : finrank K U ≤ finrank K (LinearMap.range (quotF f 1)) + finrank K (mSpace f) := by
        omega
      obtain ⟨c, hc0, hc1⟩ := exists_smul_rank_ge (quotF f 1) (quotF f 0)
      have e1 := map_mSpace_le hmax hker hδ (by omega) hMS (a := 0) (b := 1)
        (Or.inr one_ne_zero) (by rw [one_smul, zero_smul, zero_add]; exact h0')
      have e2 := map_mSpace_le hmax hker hδ (by omega) hMS (a := c) (b := 1)
        (Or.inr one_ne_zero) (by rw [add_comm (c • quotF f 0), one_smul]; omega)
      simp only [one_smul, zero_smul, zero_add] at e1 e2
      refine ⟨?_, e1⟩
      rintro _ ⟨v, hv, rfl⟩
      have h1 : f 2 v ∈ (mSpace f).map (f 0) := e1 ⟨v, hv, rfl⟩
      have h2 : c • f 1 v + f 2 v ∈ (mSpace f).map (f 0) := e2 ⟨v, hv, rfl⟩
      have h3 : c • f 1 v ∈ (mSpace f).map (f 0) := by
        have := Submodule.sub_mem _ h2 h1
        rwa [add_sub_cancel_right] at this
      have := Submodule.smul_mem _ c⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  -- `N ⊆ M`
  have hNM : LinearMap.ker (f 0) ≤ mSpace f := by
    intro n hn
    simp only [mSpace, Submodule.mem_iInf, LinearMap.mem_ker]
    intro j
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hZ j ⟨n, hn, rfl⟩)
  -- `U_* ⊆ M`
  have hUM : (⨆ j, LinearMap.range (G j) : Submodule K U) ≤ mSpace f := by
    refine iSup_le fun j => ?_
    have hG0 := range_G_zero_le_mSpace f G hC
    rintro _ ⟨y, rfl⟩
    have hmapj : ∀ i : Fin 3, (mSpace f).map (f i) ≤ (mSpace f).map (f 0) := by
      intro i
      fin_cases i
      · exact le_rfl
      · exact hmaps.1
      · exact hmaps.2
    obtain ⟨m', hm', he⟩ := hmapj j ⟨G 0 y, hG0 ⟨y, rfl⟩, rfl⟩
    rw [hC] at he
    have hdiff : G j y - m' ∈ LinearMap.ker (f 0) := by
      show f 0 (G j y - m') = 0
      rw [map_sub, he, sub_self]
    have := Submodule.add_mem _ (hNM hdiff) hm'
    rwa [sub_add_cancel] at this
  have := Submodule.finrank_mono hUM
  omega

end DeltaOne

end N4
end YangBounds

#print axioms YangBounds.N4.range_G_zero_le_mSpace
#print axioms YangBounds.N4.coupling_bound
#print axioms YangBounds.N4.coupling_bound_star
#print axioms YangBounds.N4.rank_G_zero_bound
#print axioms YangBounds.N4.sSpace_eq
#print axioms YangBounds.N4.comap_le_mSpace_of_sCore_eq_one
#print axioms YangBounds.N4.mkQ_comb
#print axioms YangBounds.N4.finrank_ker_le_sSpace
#print axioms YangBounds.N4.sum_three_smul
#print axioms YangBounds.N4.map_mSpace_le
#print axioms YangBounds.N4.delta_one_false
#print axioms YangBounds.N4.exists_smul_rank_ge
