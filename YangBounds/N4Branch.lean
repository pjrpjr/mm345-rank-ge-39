module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.N4Short
public import YangBounds.N4Relation

@[expose] public section

/-!
# `⟨4,2,m⟩`: coupling bound (SS/SS6), disjoint images, the common image line (Tline), (Inv),
the change of basis `x₃ ↦ x₂ + λx₃`, and star invariance (SI)

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the branch lemmas for `⟨4,2,m⟩` with `m ≤ 9`, used by `N4Small.lean`. Needed
for the end theorems `yang_plus_one_all`, `plus_one_bundle`, `rank_four_two_five_eq_32`
(`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-n4/N4Branch.lean` (stage 5 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Source: the proof proposal `erkundung/n2n/chatgpt-n4-beweisfassung.md`, §3.3 (last sentence),
§4.2 (SS/SS6), §4.3 ((Tline), (Inv), change of basis), §4.4 ((SI)), and the step "both `C_i`
have rank two" of §5.2.

## Abstract part

For maps `f : Fin 3 → U → Q` (`f 0` in the role of the prose `f₁`), `I = im f₁`,
`f̄_j = quotF f j` (the prose `f̄₂, f̄₃`), `M = mSpace f`, `t = tRank f`, `q = qRank f`, and maps
`G : Fin 3 → D → U` with the coupling `f_i G_j = f_j G_i`:

* (SS/SS6) (prose §4.2) is `coupling_bound` of stage 4 (`N4Relation`, Lemma 1 there):
  `dim ∑ G_j(D) + 2q ≤ 3t + dim U`. With `dim U_* ≥ dim U − e` this is `2q ≤ 3t + e`.
  It is used here, not proved again; likewise `range_G_zero_le_mSpace` (`G₁(D) ⊆ M`).
* `coupling_bound_disjoint`: if `im f̄₂ ∩ im f̄₃ = 0`, then `G₂(D) ⊆ ker f̄₃`, `G₃(D) ⊆ ker f̄₂`
  and `dim ∑ G_j(D) + q ≤ dim U + t` (the step "eines der g_i zum Nulloperator" of §5.2).
* `disjoint_of_qRank_eq_two_mul`, `ker_quotF_eq_mSpace_of_qRank_eq_two_mul`: `q = 2t` forces
  disjoint images and `ker f̄₂ = ker f̄₃ = M` (prose §5.1, §6.1, §6.2: "disjunkte Bilder und
  denselben Kern").
* `common_line` (prose (Tline)): with (MP), `⋂ ker f_i = 0`, `dim N_U = 2` and `δ ≤ 1`:
  `f₂(N) = f₃(N) = T` is a line, `f₁⁻¹(T) ⊆ M` has dimension 3, and `t ≤ ρ − 1`.
* `star_line_inv` (prose (Inv)): if moreover both `f̄_i` have rank `ρ − 1`, then
  `ker f̄₂ = ker f̄₃ = f₁⁻¹(T)`, `f_i(f₁⁻¹(T)) ⊆ T`, `∑ G_j(D) ⊆ f₁⁻¹(T)` and
  `∑_i f_i(∑ G_j(D)) ⊆ T`.
* `star_invariance` (prose (SI)): if `ker f̄₂ = ker f̄₃`, `im f̄₂ ∩ im f̄₃ = 0` and
  `h ≤ 2ρ + δ + t`, then `f_i(M) ⊆ f₁(M)` for all `i`.

## The case `n = 4`

For a decomposition of `⟨4,2,m⟩` over an infinite field and a completion `(x₀, w₁, w₂, w₃)`
with maximal `rk F_{w₁}`: `n4_coupling_bound`, `n4_coupling_bound_disjoint`, `n4_disjoint`,
`n4_common_line`, `n4_star_invariance`, and `n4_inv`, which contains the change of basis
`x₃ ↦ x₂ + λx₃` (after swapping 2 and 3 if needed): if one `f̄_i` has rank `ρ − 1` and
`dim N_U = 2`, then `dim U_* ≤ 3` and `dim ∑_x f_x(U_*) ≤ 1`. Both are basis-free.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace N4

open Module YangN4Haupt Rect Square
open YangN4Lemma13 (quotF)
open Lemma13Prime (sCore)

universe u v w

/-! ## Small facts about `quotF`, `mSpace`, `tRank`, `qRank` -/

section Facts

variable {K : Type u} [Field K] {U : Type v} [AddCommGroup U] [Module K U]
  {Q : Type w} [AddCommGroup Q] [Module K Q] (f : Fin 3 → U →ₗ[K] Q)

theorem finrank_prod_submodule {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (A : Submodule K M) (B : Submodule K N) [FiniteDimensional K A]
    [FiniteDimensional K B] : finrank K (A.prod B) = finrank K A + finrank K B := by
  have h := LinearMap.finrank_range_of_inj (f := A.subtype.prodMap B.subtype)
    (Function.Injective.prodMap A.injective_subtype B.injective_subtype)
  rw [LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype,
    Module.finrank_prod] at h
  exact h

theorem mSpace_eq_inf : mSpace f = LinearMap.ker (quotF f 0) ⊓ LinearMap.ker (quotF f 1) := by
  ext u
  simp [mSpace, Submodule.mem_iInf, Fin.forall_fin_two]

theorem quotF_apply (j : Fin 2) (u : U) :
    quotF f j u = (LinearMap.range (f 0)).mkQ (f j.succ u) := rfl

theorem quotF_eq_zero_iff (j : Fin 2) (u : U) :
    quotF f j u = 0 ↔ f j.succ u ∈ LinearMap.range (f 0) := by
  rw [quotF_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

variable [FiniteDimensional K U]

theorem finrank_range_quotF_le_tRank (j : Fin 2) :
    finrank K (LinearMap.range (quotF f j)) ≤ tRank f := by
  have : LinearMap.range (quotF f j) = (LinearMap.range (stackMap f)).map (LinearMap.proj j) := by
    rw [← LinearMap.range_comp]
    rfl
  rw [this]
  exact Submodule.finrank_map_le _ _

/-- `q + dim (im f̄₂ ∩ im f̄₃) = rk f̄₂ + rk f̄₃`. -/
theorem qRank_add_finrank_inf :
    qRank f + finrank K (LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) :
      Submodule K _) =
      finrank K (LinearMap.range (quotF f 0)) + finrank K (LinearMap.range (quotF f 1)) := by
  rw [qRank, range_sumMap_two]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _

theorem disjoint_of_qRank_eq (hq : qRank f = finrank K (LinearMap.range (quotF f 0)) +
    finrank K (LinearMap.range (quotF f 1))) :
    LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) = ⊥ := by
  have h := qRank_add_finrank_inf f
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- `q = 2t` forces disjoint images (`q ≤ rk f̄₂ + rk f̄₃ ≤ 2t`). -/
theorem disjoint_of_qRank_eq_two_mul (hq : qRank f = 2 * tRank f) :
    LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) = ⊥ := by
  have h := qRank_add_finrank_inf f
  have h0 := finrank_range_quotF_le_tRank f 0
  have h1 := finrank_range_quotF_le_tRank f 1
  exact disjoint_of_qRank_eq f (by omega)

/-- `rk f̄_j = t` forces `ker f̄_j = M`. -/
theorem ker_quotF_eq_mSpace (j : Fin 2)
    (hj : finrank K (LinearMap.range (quotF f j)) = tRank f) :
    LinearMap.ker (quotF f j) = mSpace f := by
  have hle : mSpace f ≤ LinearMap.ker (quotF f j) := iInf_le _ j
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 := LinearMap.finrank_range_add_finrank_ker (quotF f j)
  have h2 := tRank_add_finrank_mSpace f
  omega

/-- `q = 2t` forces `ker f̄₂ = ker f̄₃ = M`. -/
theorem ker_quotF_eq_mSpace_of_qRank_eq_two_mul (hq : qRank f = 2 * tRank f) (j : Fin 2) :
    LinearMap.ker (quotF f j) = mSpace f := by
  have h := qRank_add_finrank_inf f
  have h0 := finrank_range_quotF_le_tRank f 0
  have h1 := finrank_range_quotF_le_tRank f 1
  refine ker_quotF_eq_mSpace f j ?_
  fin_cases j
  · show finrank K (LinearMap.range (quotF f 0)) = tRank f
    omega
  · show finrank K (LinearMap.range (quotF f 1)) = tRank f
    omega

omit [FiniteDimensional K U] in
/-- With (MP) `f_j(N) ⊆ I`: `N_U ⊆ M`. -/
theorem ker_le_mSpace
    (hZ : ∀ j : Fin 2, (LinearMap.ker (f 0)).map (f j.succ) ≤ LinearMap.range (f 0)) :
    LinearMap.ker (f 0) ≤ mSpace f := by
  intro n hn
  simp only [mSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro j
  rw [quotF_eq_zero_iff]
  exact hZ j ⟨n, hn, rfl⟩

/-- With (MP): `t ≤ ρ`. -/
theorem tRank_le
    (hZ : ∀ j : Fin 2, (LinearMap.ker (f 0)).map (f j.succ) ≤ LinearMap.range (f 0)) :
    tRank f ≤ finrank K (LinearMap.range (f 0)) := by
  have h1 := Submodule.finrank_mono (ker_le_mSpace f hZ)
  have h2 := tRank_add_finrank_mSpace f
  have h3 := LinearMap.finrank_range_add_finrank_ker (f 0)
  omega

variable [FiniteDimensional K Q]

omit [FiniteDimensional K Q] in
/-- `δ ≤ 2 dim N_U`. -/
theorem sCore_le_two_mul_finrank_ker : sCore f ≤ 2 * finrank K (LinearMap.ker (f 0)) := by
  unfold sCore
  rw [iSup_fin_two]
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
  have h1 := Submodule.finrank_map_le (f (0 : Fin 2).succ) (LinearMap.ker (f 0))
  have h2 := Submodule.finrank_map_le (f (1 : Fin 2).succ) (LinearMap.ker (f 0))
  omega

end Facts

/-! ## The coupling bound (SS/SS6) and disjoint images -/

section Coupling

variable {K : Type u} [Field K] {U : Type v} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  {Q : Type w} [AddCommGroup Q] [Module K Q] {Dv : Type*} [AddCommGroup Dv] [Module K Dv]
  (f : Fin 3 → U →ₗ[K] Q) (G : Fin 3 → Dv →ₗ[K] U) (hC : ∀ i j y, f i (G j y) = f j (G i y))
include hC

omit [FiniteDimensional K U] in
/-- `f̄₃ G₂ = f̄₂ G₃`. -/
theorem quotF_coupling (y : Dv) : quotF f 1 (G 1 y) = quotF f 0 (G 2 y) := by
  rw [quotF_apply, quotF_apply]
  congr 1
  exact hC 2 1 y

/-- **Disjoint images** (prose §5.2, "eines der g_i zum Nulloperator"): if
`im f̄₂ ∩ im f̄₃ = 0`, then `G₂(D) ⊆ ker f̄₃`, `G₃(D) ⊆ ker f̄₂`, and
`dim ∑_j G_j(D) + q ≤ dim U + t`. -/
theorem coupling_bound_disjoint
    (hdisj : LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) = ⊥) :
    finrank K (⨆ j, LinearMap.range (G j) : Submodule K U) + qRank f ≤
      finrank K U + tRank f := by
  have hzero : ∀ y, quotF f 1 (G 1 y) = 0 ∧ quotF f 0 (G 2 y) = 0 := by
    intro y
    have hmem : quotF f 0 (G 2 y) ∈
        LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) :=
      ⟨⟨_, rfl⟩, by rw [← quotF_coupling f G hC]; exact ⟨_, rfl⟩⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    exact ⟨by rw [quotF_coupling f G hC]; exact hmem, hmem⟩
  have hG : (⨆ j, LinearMap.range (G j) : Submodule K U) ≤
      LinearMap.ker (quotF f 0) ⊔ LinearMap.ker (quotF f 1) := by
    refine iSup_le fun j => ?_
    fin_cases j
    · exact (range_G_zero_le_mSpace f G hC).trans ((mSpace_eq_inf f).le.trans
        (inf_le_left.trans le_sup_left))
    · rintro _ ⟨y, rfl⟩
      exact Submodule.mem_sup_right (hzero y).1
    · rintro _ ⟨y, rfl⟩
      exact Submodule.mem_sup_left (hzero y).2
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (quotF f 0))
    (LinearMap.ker (quotF f 1))
  rw [← mSpace_eq_inf] at hsup
  have h0 := LinearMap.finrank_range_add_finrank_ker (quotF f 0)
  have h1 := LinearMap.finrank_range_add_finrank_ker (quotF f 1)
  have hq := qRank_add_finrank_inf f
  rw [hdisj, finrank_bot] at hq
  have ht := tRank_add_finrank_mSpace f
  have hGs := Submodule.finrank_mono hG
  omega

/-- **`q = 2t`** (prose §5.1, §6.1, §6.2): `∑_j G_j(D) ⊆ M`, and `∑_i f_i(M) ⊆ I`. -/
theorem iSup_range_le_mSpace (hq : qRank f = 2 * tRank f) :
    (⨆ j, LinearMap.range (G j) : Submodule K U) ≤ mSpace f := by
  have hdisj := disjoint_of_qRank_eq_two_mul f hq
  have hker : LinearMap.ker (quotF f 0) = LinearMap.ker (quotF f 1) := by
    rw [ker_quotF_eq_mSpace_of_qRank_eq_two_mul f hq 0,
      ker_quotF_eq_mSpace_of_qRank_eq_two_mul f hq 1]
  obtain ⟨h1, h2⟩ := range_le_mSpace_of_disjoint f G hC hdisj hker
  refine iSup_le fun j => ?_
  fin_cases j
  · exact range_G_zero_le_mSpace f G hC
  · exact h1
  · exact h2

omit hC [FiniteDimensional K U] in
theorem map_mSpace_le_range (j : Fin 3) : (mSpace f).map (f j) ≤ LinearMap.range (f 0) := by
  rintro _ ⟨p, hp, rfl⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · exact ⟨p, rfl⟩
  · have := (Submodule.mem_iInf _).mp hp j
    rw [LinearMap.mem_ker, quotF_eq_zero_iff] at this
    exact this

end Coupling

/-! ## The common image line (Tline) and (Inv) -/

section Line

variable {K : Type u} [Field K] {U : Type v} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  {Q : Type w} [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
  {f : Fin 3 → U →ₗ[K] Q}
  (hZ : ∀ j : Fin 2, (LinearMap.ker (f 0)).map (f j.succ) ≤ LinearMap.range (f 0))
  (hCB : ∀ (j : Fin 2) (n p : U), f 0 n = 0 → f 0 p = f j.succ n →
    f j.succ p ∈ LinearMap.range (f 0))
  (hD : kerD f = ⊥) (hN : finrank K (LinearMap.ker (f 0)) = 2) (hδ : sCore f ≤ 1)

include hZ hCB hD hN hδ

omit [FiniteDimensional K Q] in
/-- **(Tline)** (prose §4.3): with (MP), `⋂ ker f_i = 0`, `dim N_U = 2` and `δ ≤ 1`, the
spaces `f₂(N)` and `f₃(N)` are the same line `T ⊆ I`, `f₁⁻¹(T) ⊆ M` has dimension 3, and
`t ≤ ρ − 1`. -/
theorem common_line :
    (LinearMap.ker (f 0)).map (f 2) = (LinearMap.ker (f 0)).map (f 1) ∧
      finrank K ((LinearMap.ker (f 0)).map (f 1)) = 1 ∧
      ((LinearMap.ker (f 0)).map (f 1)).comap (f 0) ≤ mSpace f ∧
      finrank K (((LinearMap.ker (f 0)).map (f 1)).comap (f 0)) = 3 ∧
      tRank f + 1 ≤ finrank K (LinearMap.range (f 0)) := by
  have hTsc : sCore f = finrank K ((LinearMap.ker (f 0)).map (f 1) ⊔
      (LinearMap.ker (f 0)).map (f 2) : Submodule K Q) := by
    unfold sCore
    rw [iSup_fin_two]
    rfl
  -- `n ↦ (f₂n, f₃n)` is injective on `N`
  let ψ : LinearMap.ker (f 0) →ₗ[K] (LinearMap.ker (f 0)).map (f 1) ×
      (LinearMap.ker (f 0)).map (f 2) :=
    (((f 1).domRestrict (LinearMap.ker (f 0))).codRestrict ((LinearMap.ker (f 0)).map (f 1))
        fun n => Submodule.mem_map_of_mem n.2).prod
      (((f 2).domRestrict (LinearMap.ker (f 0))).codRestrict ((LinearMap.ker (f 0)).map (f 2))
        fun n => Submodule.mem_map_of_mem n.2)
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro n hn
    have hn' := LinearMap.mem_ker.mp hn
    have h1 : f 1 n = 0 := congrArg Subtype.val (congrArg Prod.fst hn')
    have h2 : f 2 n = 0 := congrArg Subtype.val (congrArg Prod.snd hn')
    have hmem : (n : U) ∈ kerD f := mem_kerD.mpr fun i => by
      fin_cases i
      · exact n.2
      · exact h1
      · exact h2
    rw [hD, Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot]
    exact Subtype.ext hmem
  have hdimψ := LinearMap.finrank_le_finrank_of_injective hψ
  rw [Module.finrank_prod, hN] at hdimψ
  have hS₂ := Submodule.finrank_mono (le_sup_left : (LinearMap.ker (f 0)).map (f 1) ≤
    (LinearMap.ker (f 0)).map (f 1) ⊔ (LinearMap.ker (f 0)).map (f 2))
  have hS₃ := Submodule.finrank_mono (le_sup_right : (LinearMap.ker (f 0)).map (f 2) ≤
    (LinearMap.ker (f 0)).map (f 1) ⊔ (LinearMap.ker (f 0)).map (f 2))
  have h2eq := Submodule.eq_of_le_of_finrank_le
    (le_sup_left : (LinearMap.ker (f 0)).map (f 1) ≤
      (LinearMap.ker (f 0)).map (f 1) ⊔ (LinearMap.ker (f 0)).map (f 2)) (by omega)
  have h3eq := Submodule.eq_of_le_of_finrank_le
    (le_sup_right : (LinearMap.ker (f 0)).map (f 2) ≤
      (LinearMap.ker (f 0)).map (f 1) ⊔ (LinearMap.ker (f 0)).map (f 2)) (by omega)
  have hS : (LinearMap.ker (f 0)).map (f 2) = (LinearMap.ker (f 0)).map (f 1) :=
    h3eq.trans h2eq.symm
  have hS1 : finrank K ((LinearMap.ker (f 0)).map (f 1)) = 1 := by omega
  -- `f₁⁻¹(T) ⊆ M`
  have hcomapM : ((LinearMap.ker (f 0)).map (f 1)).comap (f 0) ≤ mSpace f := by
    rw [mSpace_eq_inf]
    refine le_inf (comap_le_ker_quotF hCB 0) ?_
    have := comap_le_ker_quotF hCB 1
    rw [Fin.succ_one_eq_two, hS] at this
    exact this
  have hcomap : finrank K (((LinearMap.ker (f 0)).map (f 1)).comap (f 0)) = 3 := by
    have := finrank_comap_of_le_range (f 0) (hZ 0)
    rw [hN, Fin.succ_zero_eq_one] at this
    omega
  refine ⟨hS, hS1, hcomapM, hcomap, ?_⟩
  have h1 := Submodule.finrank_mono hcomapM
  have h2 := tRank_add_finrank_mSpace f
  have h3 := LinearMap.finrank_range_add_finrank_ker (f 0)
  omega

omit [FiniteDimensional K Q] in
/-- **(Inv)** (prose §4.3): in the situation of (Tline), if both `f̄_i` have rank `ρ − 1`, then
`ker f̄₂ = ker f̄₃ = f₁⁻¹(T)`, every `f_i` maps `f₁⁻¹(T)` into `T`, and for maps `G_j` with the
coupling, `∑_j G_j(D) ⊆ f₁⁻¹(T)` (dimension 3) and `∑_i f_i(∑_j G_j(D)) ⊆ T` (dimension 1). -/
theorem star_line_inv
    (hCAB : ∀ (j : Fin 2) (n p p' : U), f 0 n = 0 → f 0 p = f j.succ n →
      f 0 p' = f j.succ p → f j.succ p' ∈ LinearMap.range (f 0))
    (hc : ∀ j : Fin 2, finrank K (LinearMap.range (quotF f j)) + 1 =
      finrank K (LinearMap.range (f 0)))
    {Dv : Type*} [AddCommGroup Dv] [Module K Dv] (G : Fin 3 → Dv →ₗ[K] U)
    (hC : ∀ i j y, f i (G j y) = f j (G i y)) :
    (⨆ j, LinearMap.range (G j) : Submodule K U) ≤
        ((LinearMap.ker (f 0)).map (f 1)).comap (f 0) ∧
      finrank K (((LinearMap.ker (f 0)).map (f 1)).comap (f 0)) = 3 ∧
      (⨆ i, (⨆ j, LinearMap.range (G j) : Submodule K U).map (f i) : Submodule K Q) ≤
        (LinearMap.ker (f 0)).map (f 1) ∧
      finrank K ((LinearMap.ker (f 0)).map (f 1)) = 1 := by
  obtain ⟨hS, hS1, -, hcomap, -⟩ := common_line hZ hCB hD hN hδ
  have hSj : ∀ j : Fin 2, (LinearMap.ker (f 0)).map (f j.succ) =
      (LinearMap.ker (f 0)).map (f 1) := by
    intro j
    fin_cases j
    · rfl
    · exact hS
  -- `ker f̄_j = f₁⁻¹(T)`
  have hker : ∀ j : Fin 2, LinearMap.ker (quotF f j) =
      ((LinearMap.ker (f 0)).map (f 1)).comap (f 0) := by
    intro j
    have hle : ((LinearMap.ker (f 0)).map (f 1)).comap (f 0) ≤ LinearMap.ker (quotF f j) := by
      have := comap_le_ker_quotF hCB j
      rw [hSj j] at this
      exact this
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have h1 := LinearMap.finrank_range_add_finrank_ker (quotF f j)
    have h2 := LinearMap.finrank_range_add_finrank_ker (f 0)
    have := hc j
    omega
  -- `f_i(f₁⁻¹(T)) ⊆ T`
  have hmapT : ∀ i : Fin 3, (((LinearMap.ker (f 0)).map (f 1)).comap (f 0)).map (f i) ≤
      (LinearMap.ker (f 0)).map (f 1) := by
    intro i
    rintro _ ⟨p, hp, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hp
    · have hp0 : f 0 p ∈ (LinearMap.ker (f 0)).map (f j.succ) := by
        rw [hSj j]
        exact hp
      obtain ⟨n, hn, hnp⟩ := hp0
      obtain ⟨p', hp'⟩ := hCB j n p hn hnp.symm
      have hp'' := hCAB j n p p' hn hnp.symm hp'
      have : p' ∈ ((LinearMap.ker (f 0)).map (f 1)).comap (f 0) := by
        rw [← hker j, LinearMap.mem_ker, quotF_eq_zero_iff]
        exact hp''
      rw [← hp']
      exact this
  -- `∑ G_j(D) ⊆ f₁⁻¹(T)`
  have hM : mSpace f = ((LinearMap.ker (f 0)).map (f 1)).comap (f 0) := by
    rw [mSpace_eq_inf, hker 0, hker 1, inf_idem]
  have hG : (⨆ j, LinearMap.range (G j) : Submodule K U) ≤
      ((LinearMap.ker (f 0)).map (f 1)).comap (f 0) := by
    refine iSup_le fun j => ?_
    rintro _ ⟨y, rfl⟩
    have h0 : G 0 y ∈ ((LinearMap.ker (f 0)).map (f 1)).comap (f 0) :=
      hM ▸ range_G_zero_le_mSpace f G hC ⟨y, rfl⟩
    show f 0 (G j y) ∈ (LinearMap.ker (f 0)).map (f 1)
    rw [hC 0 j y]
    exact hmapT j ⟨_, h0, rfl⟩
  refine ⟨hG, hcomap, ?_, hS1⟩
  exact iSup_le fun i => (Submodule.map_mono hG).trans (hmapT i)

end Line

/-! ## Star invariance (SI) -/

section SI

variable {K : Type u} [Field K] {U : Type v} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  {Q : Type w} [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]

/-- **(SI)** (prose §4.4), basis-free: if `ker f̄₂ = ker f̄₃`, `im f̄₂ ∩ im f̄₃ = 0` and equality
holds in (S_t), `h ≤ 2ρ + δ + t`, then `f_i(M) ⊆ f₁(M)` for all `i` (the prose
`A_i(K_C) ⊆ K_C`, here for all of `M = N_U ⊕ K_C`). -/
theorem star_invariance (f : Fin 3 → U →ₗ[K] Q)
    (hdisj : LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) = ⊥)
    (hker : LinearMap.ker (quotF f 0) = LinearMap.ker (quotF f 1))
    (hh : finrank K (LinearMap.range (skewExt (sumMap f))) ≤
      2 * finrank K (LinearMap.range (f 0)) + sCore f + tRank f) (i : Fin 3) :
    (mSpace f).map (f i) ≤ (mSpace f).map (f 0) := by
  classical
  rw [range_skewExt_eq_Hmap] at hh
  set I := LinearMap.range (f 0) with hI
  set H := Hmap f with hH
  -- `Pr(z) = (−[z₃], [z₂])`, so that `Pr(H̃(0, 0, v)) = (f̄₂ v, f̄₃ v)`
  let Pr : (Fin 3 → Q) →ₗ[K] (Fin 2 → Q ⧸ I) :=
    LinearMap.pi ![-(I.mkQ ∘ₗ LinearMap.proj 2), I.mkQ ∘ₗ LinearMap.proj 1]
  have hPrH : ∀ v, Pr (H (0, 0, v)) = stackMap f v := by
    intro v
    funext j
    fin_cases j
    · simp [Pr, hH, Hmap_apply, stackMap, quotF_apply]
    · simp [Pr, hH, Hmap_apply, stackMap, quotF_apply]
  -- the star image `S_H = H̃(U, U, 0)`
  let ι : U × U →ₗ[K] U × U × U :=
    (LinearMap.fst K U U).prod ((LinearMap.snd K U U).prod 0)
  set SH := LinearMap.range (H ∘ₗ ι) with hSH
  set X := LinearMap.range H ⊓ LinearMap.ker Pr with hX
  have hHι : ∀ a b, H (ι (a, b)) = ![f 1 a + f 2 b, -f 0 a, -f 0 b] := by
    intro a b
    simp [ι, hH, Hmap_apply]
  have hSX : SH ≤ X := by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine Submodule.mem_inf.mpr ⟨⟨_, rfl⟩, ?_⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hHι]
    funext j
    fin_cases j
    · simp [Pr, hI]
    · simp [Pr, hI]
  -- `dim X ≤ h − t`
  have hXdim : finrank K X + tRank f ≤ finrank K (LinearMap.range H) := by
    have h : finrank K ((LinearMap.range H).map Pr) + finrank K X =
        finrank K (LinearMap.range H) :=
      YangN4Lemma13.finrank_map_add_finrank_inf_ker Pr (LinearMap.range H)
    have hle : LinearMap.range (stackMap f) ≤ (LinearMap.range H).map Pr := by
      rintro _ ⟨v, rfl⟩
      exact ⟨H (0, 0, v), ⟨_, rfl⟩, hPrH v⟩
    have h2 : finrank K (LinearMap.range (stackMap f)) ≤
        finrank K ((LinearMap.range H).map Pr) := Submodule.finrank_mono hle
    have h3 : tRank f = finrank K (LinearMap.range (stackMap f)) := rfl
    omega
  -- `dim S_H ≥ 2ρ + δ`
  have hSHdim : 2 * finrank K I + sCore f ≤ finrank K SH := by
    let P : (Fin 3 → Q) →ₗ[K] Q × Q := (LinearMap.proj 1).prod (LinearMap.proj 2)
    have h : finrank K (SH.map P) + finrank K (SH ⊓ LinearMap.ker P : Submodule K _) =
        finrank K SH := YangN4Lemma13.finrank_map_add_finrank_inf_ker P SH
    have hle1 : I.prod I ≤ SH.map P := by
      rintro ⟨_, _⟩ ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      refine ⟨H (ι (-a, -b)), ⟨_, rfl⟩, ?_⟩
      rw [hHι]
      simp [P]
    set T : Submodule K Q := ⨆ j : Fin 2, (LinearMap.ker (f 0)).map (f j.succ) with hT
    have hle2 : T.map (LinearMap.single K (fun _ : Fin 3 => Q) 0) ≤ SH ⊓ LinearMap.ker P := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hT, iSup_fin_two] at hz
      obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
      refine Submodule.mem_inf.mpr ⟨⟨(a, b), ?_⟩, ?_⟩
      · rw [LinearMap.comp_apply, hHι, LinearMap.mem_ker.mp ha, LinearMap.mem_ker.mp hb]
        funext j
        fin_cases j <;> simp
      · rw [LinearMap.mem_ker]
        simp [P]
    have h1 : finrank K (I.prod I) ≤ finrank K (SH.map P) := Submodule.finrank_mono hle1
    have h2 : finrank K (T.map (LinearMap.single K (fun _ : Fin 3 => Q) 0)) ≤
        finrank K (SH ⊓ LinearMap.ker P : Submodule K _) := Submodule.finrank_mono hle2
    rw [finrank_prod_submodule] at h1
    have h3 : finrank K T = finrank K (T.map (LinearMap.single K (fun _ : Fin 3 => Q) 0)) :=
      (Submodule.equivMapOfInjective _
        (Pi.single_injective (M := fun _ : Fin 3 => Q) 0) T).finrank_eq
    have hTd : sCore f = finrank K T := rfl
    omega
  -- `S_H = X`
  have hEq : SH = X := Submodule.eq_of_le_of_finrank_le hSX (by omega)
  -- `p ∈ M`: `H̃(0, 0, p) ∈ X = S_H`
  have hMk : mSpace f = LinearMap.ker (quotF f 0) := by
    rw [mSpace_eq_inf, ← hker, inf_idem]
  rintro _ ⟨p, hp, rfl⟩
  have hpX : H (0, 0, p) ∈ X := by
    refine Submodule.mem_inf.mpr ⟨⟨_, rfl⟩, ?_⟩
    rw [LinearMap.mem_ker, hPrH, ← LinearMap.mem_ker, ker_stackMap]
    exact hp
  rw [← hEq] at hpX
  obtain ⟨⟨a, b⟩, hab⟩ := hpX
  rw [LinearMap.comp_apply, hHι] at hab
  have e0 : f 1 a + f 2 b = 0 := by
    have := congrFun hab 0
    simpa [hH, Hmap_apply] using this
  have e1 : -f 0 a = f 2 p := by
    have := congrFun hab 1
    simpa [hH, Hmap_apply] using this
  have e2 : -f 0 b = -f 1 p := by
    have := congrFun hab 2
    simpa [hH, Hmap_apply] using this
  -- `f̄₂ a = −f̄₃ b ∈ im f̄₂ ∩ im f̄₃ = 0`
  have hq : quotF f 0 a = -quotF f 1 b := by
    rw [quotF_apply, quotF_apply, ← map_neg]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [eq_neg_of_add_eq_zero_left e0]
  have hmem : quotF f 0 a ∈ LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) :=
    Submodule.mem_inf.mpr ⟨⟨a, rfl⟩, by rw [hq]; exact ⟨-b, map_neg _ _⟩⟩
  rw [hdisj, Submodule.mem_bot] at hmem
  have ha : a ∈ mSpace f := by rw [hMk]; exact hmem
  have hb : b ∈ mSpace f := by
    rw [hMk, hker, LinearMap.mem_ker]
    have : -quotF f 1 b = 0 := by rw [← hq]; exact hmem
    exact neg_eq_zero.mp this
  refine Fin.cases ⟨p, hp, rfl⟩ (fun j => ?_) i
  fin_cases j
  · exact ⟨b, hb, neg_injective e2⟩
  · exact ⟨-a, (mSpace f).neg_mem ha, by rw [map_neg]; exact e1⟩

end SI

/-! ## Changes of completion -/

section Completion

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

theorem fX_add (x x' : Fin (d + 1) → K) : fX alg (x + x') = fX alg x + fX alg x' :=
  Submodule.linearMap_qext _ (LinearMap.ext fun y => by simp [starMap_add])

theorem fX_smul (c : K) (x : Fin (d + 1) → K) : fX alg (c • x) = c • fX alg x :=
  Submodule.linearMap_qext _ (LinearMap.ext fun y => by simp [starMap_smul])

end Completion

section Shear

variable {K : Type u} [Field K] {w : Fin 3 → Fin 4 → K}
  (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K))
include hw

/-- The completion `(x₀, w₁, w₃, w₂)`. -/
theorem linearIndependent_swap :
    LinearIndependent K (Fin.cons (Pi.single 0 1) ![w 0, w 2, w 1] : Fin 4 → Fin 4 → K) := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have h := hw ![g 0, g 1, g 3, g 2] (by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ] at hg ⊢
    simp at hg ⊢
    rw [← hg]
    module)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp at h0 h1 h2 h3
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · simp_all
  · simp_all

/-- The completion `(x₀, w₁, w₂, w₂ + c w₃)` for `c ≠ 0` (prose §4.3: `x₃ ↦ x₂ + λx₃`). -/
theorem linearIndependent_shear {c : K} (hc : c ≠ 0) :
    LinearIndependent K
      (Fin.cons (Pi.single 0 1) ![w 0, w 1, w 1 + c • w 2] : Fin 4 → Fin 4 → K) := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have h := hw ![g 0, g 1, g 2 + g 3, g 3 * c] (by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ] at hg ⊢
    simp at hg ⊢
    rw [← hg]
    module)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp at h0 h1 h2 h3
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · simp_all
  · simp_all

end Shear

/-! ## The case `n = 4` -/

section N4

variable {K : Type u} [Field K] {m r : ℕ} (alg : BilinearAlgorithm K 4 2 m r) (h1 : SN1 alg)
  {w : Fin 3 → Fin 4 → K}
  (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K))
include hw

/-- **(SS/SS6) for `n = 4`** (prose §4.2): `dim U_* + 2q ≤ 3t + dim U`. -/
theorem n4_coupling_bound :
    finrank K (Ustar alg h1) + 2 * qRank (fun j => fX alg (w j)) ≤
      3 * tRank (fun j => fX alg (w j)) + finrank K ((Fin m → K) ⧸ commonKer alg) := by
  have h := coupling_bound (fun j => fX alg (w j)) (fun j => Gmap alg h1 (w j))
    (fun i j y => coupling alg h1 (w i) (w j) y)
  rwa [iSup_range_Gmap_completion alg h1 hw] at h

/-- **Disjoint images, `n = 4`** (prose §5.2): `dim U_* + q ≤ dim U + t`. -/
theorem n4_coupling_bound_disjoint
    (hdisj : LinearMap.range (quotF (fun j => fX alg (w j)) 0) ⊓
      LinearMap.range (quotF (fun j => fX alg (w j)) 1) = ⊥) :
    finrank K (Ustar alg h1) + qRank (fun j => fX alg (w j)) ≤
      finrank K ((Fin m → K) ⧸ commonKer alg) + tRank (fun j => fX alg (w j)) := by
  have h := coupling_bound_disjoint (fun j => fX alg (w j)) (fun j => Gmap alg h1 (w j))
    (fun i j y => coupling alg h1 (w i) (w j) y) hdisj
  rwa [iSup_range_Gmap_completion alg h1 hw] at h

/-- **`q = 2t`, `n = 4`** (prose §5.1, §6.1, §6.2): `U_* ⊆ M` and `∑_x f_x(U_*) ⊆ I`. -/
theorem n4_disjoint (hq : qRank (fun j => fX alg (w j)) = 2 * tRank (fun j => fX alg (w j))) :
    Ustar alg h1 ≤ mSpace (fun j => fX alg (w j)) ∧
      (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)) ≤
        LinearMap.range (fX alg (w 0)) := by
  have h := iSup_range_le_mSpace (fun j => fX alg (w j)) (fun j => Gmap alg h1 (w j))
    (fun i j y => coupling alg h1 (w i) (w j) y) hq
  rw [iSup_range_Gmap_completion alg h1 hw] at h
  refine ⟨h, ?_⟩
  rw [← iSup_map_fX_completion hw]
  exact iSup_le fun j => (Submodule.map_mono h).trans
    (map_mSpace_le_range (fun j => fX alg (w j)) j)

variable [Infinite K] (hmax : ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
    finrank K (LinearMap.range (starMap alg (w 0))))
include hmax

omit hw in
theorem n4_hZ (j : Fin 2) :
    (LinearMap.ker (fX alg (w 0))).map (fX alg (w j.succ)) ≤ LinearMap.range (fX alg (w 0)) :=
  (mp_single (f := fun j => fX alg (w j)) (rkComb_fXFamily_le (j₀ := 0) hmax) j.succ).1

omit hw in
theorem n4_hCB (j : Fin 2) (n p : (Fin m → K) ⧸ commonKer alg) (hn : fX alg (w 0) n = 0)
    (hp : fX alg (w 0) p = fX alg (w j.succ) n) :
    fX alg (w j.succ) p ∈ LinearMap.range (fX alg (w 0)) :=
  (mp_single (f := fun j => fX alg (w j)) (rkComb_fXFamily_le (j₀ := 0) hmax) j.succ).2 n p hn hp

omit hw in
theorem n4_hCAB (j : Fin 2) (n p p' : (Fin m → K) ⧸ commonKer alg) (hn : fX alg (w 0) n = 0)
    (hp : fX alg (w 0) p = fX alg (w j.succ) n) (hp' : fX alg (w 0) p' = fX alg (w j.succ) p) :
    fX alg (w j.succ) p' ∈ LinearMap.range (fX alg (w 0)) := by
  have h := mp_CAB (f := fun j => fX alg (w j)) (rkComb_fXFamily_le (j₀ := 0) hmax)
    (Pi.single j.succ 1) (n := n) (p := p) (p' := p') hn
    (by rw [sum_single_smul]; exact hp) (by rw [sum_single_smul]; exact hp')
  rwa [sum_single_smul] at h

/-- **(SI) for `n = 4`** (prose §4.4 with §5.1): if `q = 2t` and `h ≤ 2ρ + δ + t`, then
`dim ∑_x f_x(U_*) + t ≤ ρ`. -/
theorem n4_star_invariance
    (hq : qRank (fun j => fX alg (w j)) = 2 * tRank (fun j => fX alg (w j)))
    (hh : finrank K (LinearMap.range (skewExt (sumMap fun j => fX alg (w j)))) ≤
      2 * finrank K (LinearMap.range (fX alg (w 0))) + sCore (fun j => fX alg (w j)) +
        tRank (fun j => fX alg (w j))) :
    finrank K (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)) +
      tRank (fun j => fX alg (w j)) ≤ finrank K (LinearMap.range (fX alg (w 0))) := by
  set f : Fin 3 → _ := fun j => fX alg (w j) with hf
  have hdisj := disjoint_of_qRank_eq_two_mul f hq
  have hker : LinearMap.ker (quotF f 0) = LinearMap.ker (quotF f 1) := by
    rw [ker_quotF_eq_mSpace_of_qRank_eq_two_mul f hq 0,
      ker_quotF_eq_mSpace_of_qRank_eq_two_mul f hq 1]
  have hSI := star_invariance f hdisj hker hh
  have hU := (n4_disjoint alg h1 hw hq).1
  have hle : (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)) ≤
      (mSpace f).map (f 0) := by
    rw [← iSup_map_fX_completion hw]
    exact iSup_le fun j => (Submodule.map_mono hU).trans (hSI j)
  have hN : LinearMap.ker (f 0) ≤ mSpace f := ker_le_mSpace f (n4_hZ alg hmax)
  have h2 : finrank K ((mSpace f).map (f 0)) + finrank K (mSpace f ⊓ LinearMap.ker (f 0) :
      Submodule K _) = finrank K (mSpace f) :=
    YangN4Lemma13.finrank_map_add_finrank_inf_ker (f 0) (mSpace f)
  rw [inf_eq_right.mpr hN] at h2
  have h3 := tRank_add_finrank_mSpace f
  have h4 := LinearMap.finrank_range_add_finrank_ker (f 0)
  have h5 := Submodule.finrank_mono hle
  have h6 : finrank K (LinearMap.range (f 0)) = finrank K (LinearMap.range (fX alg (w 0))) := rfl
  omega

variable (hr : r ≤ 6 * m + 1)
include hr

omit [Infinite K] hw hmax hr in
theorem n4_sCore_eq (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K)) :
    sCore (fun j => fX alg (w j)) = sCore (fun j => starMap alg (w j)) :=
  (n4_quotient_ranks alg hw).2.2.2.1

include h1 in
/-- `δ ≤ 1` on `U`. -/
theorem n4_delta_le_one_U : sCore (fun j => fX alg (w j)) ≤ 1 := by
  rw [n4_sCore_eq alg hw]
  exact n4_delta_le_one hmax h1 hr hw

include h1 in
/-- **(Tline) for `n = 4`** (prose §4.3): if `dim N_U = 2`, then `t ≤ ρ − 1` and
`rk f̄_j ≤ ρ − 1`. -/
theorem n4_common_line (hN : finrank K (LinearMap.ker (fX alg (w 0))) = 2) :
    tRank (fun j => fX alg (w j)) + 1 ≤ finrank K (LinearMap.range (fX alg (w 0))) :=
  (common_line (f := fun j => fX alg (w j)) (n4_hZ alg hmax) (n4_hCB alg hmax)
    (n4_quotient_ranks alg hw).2.2.2.2.1 hN (n4_delta_le_one_U alg h1 hw hmax hr)).2.2.2.2

/-- **(Inv) for `n = 4`, first case** (prose §4.3): if `dim N_U = 2` and `rk f̄₂ = ρ − 1`,
then after the change of basis `x₃ ↦ x₂ + λx₃` both quotient maps have rank `ρ − 1`, and
`dim U_* ≤ 3`, `dim ∑_x f_x(U_*) ≤ 1`. -/
theorem n4_inv_aux (hN : finrank K (LinearMap.ker (fX alg (w 0))) = 2)
    (hc : finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 0)) + 1 =
      finrank K (LinearMap.range (fX alg (w 0)))) :
    finrank K (Ustar alg h1) ≤ 3 ∧
      finrank K (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)) ≤ 1 := by
  classical
  set f : Fin 3 → _ := fun j => fX alg (w j) with hf
  -- choose `λ ≠ 0` with `rk (f̄₂ + λ f̄₃) ≥ rk f̄₂`
  have hfin := finite_finrank_range_lt (quotF f 0) (quotF f 1)
  obtain ⟨c, hcB⟩ := Infinite.exists_notMem_finset (hfin.toFinset ∪ {0})
  rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt,
    Finset.mem_singleton] at hcB
  obtain ⟨hcr, hc0⟩ := hcB
  set w' : Fin 3 → Fin 4 → K := ![w 0, w 1, w 1 + c • w 2] with hw'def
  have hw' := linearIndependent_shear hw hc0
  have hmax' : ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
      finrank K (LinearMap.range (starMap alg (w' 0))) := hmax
  set f' : Fin 3 → _ := fun j => fX alg (w' j) with hf'
  have hN' : finrank K (LinearMap.ker (fX alg (w' 0))) = 2 := hN
  -- the rank of the new second quotient map
  have hker : LinearMap.ker (quotF f' 1) = LinearMap.ker (quotF f 0 + c • quotF f 1) := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply,
      quotF_apply, quotF_apply, quotF_apply, ← map_smul, ← map_add, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    show fX alg (w 1 + c • w 2) u ∈ _ ↔ _
    rw [fX_add, fX_smul]
    rfl
  have hr1 := LinearMap.finrank_range_add_finrank_ker (quotF f' 1)
  have hr2 := LinearMap.finrank_range_add_finrank_ker (quotF f 0 + c • quotF f 1)
  rw [← hker] at hr2
  have hc1 : finrank K (LinearMap.range (quotF f 0)) ≤ finrank K (LinearMap.range (quotF f' 1)) := by
    omega
  -- (Tline) for the new completion
  have ht' : tRank f' + 1 ≤ finrank K (LinearMap.range (fX alg (w 0))) :=
    n4_common_line alg h1 hw' hmax' hr hN'
  have hle0 : finrank K (LinearMap.range (quotF f 0)) ≤ tRank f' :=
    finrank_range_quotF_le_tRank f' 0
  have hle1 : finrank K (LinearMap.range (quotF f' 1)) ≤ tRank f' :=
    finrank_range_quotF_le_tRank f' 1
  have hc0 : finrank K (LinearMap.range (quotF f 0)) + 1 =
      finrank K (LinearMap.range (fX alg (w 0))) := hc
  have hc' : ∀ j : Fin 2, finrank K (LinearMap.range (quotF f' j)) + 1 =
      finrank K (LinearMap.range (f' 0)) := by
    intro j
    fin_cases j
    · show finrank K (LinearMap.range (quotF f 0)) + 1 = finrank K (LinearMap.range (fX alg (w 0)))
      omega
    · show finrank K (LinearMap.range (quotF f' 1)) + 1 = finrank K (LinearMap.range (fX alg (w 0)))
      omega
  have hinv := star_line_inv (f := f') (n4_hZ alg hmax') (n4_hCB alg hmax')
    (n4_quotient_ranks alg hw').2.2.2.2.1 hN' (n4_delta_le_one_U alg h1 hw' hmax' hr)
    (n4_hCAB alg hmax') hc' (fun j => Gmap alg h1 (w' j))
    (fun i j y => coupling alg h1 (w' i) (w' j) y)
  rw [iSup_range_Gmap_completion alg h1 hw', iSup_map_fX_completion hw'] at hinv
  obtain ⟨hU, h3, hS, h1'⟩ := hinv
  have a := Submodule.finrank_mono hU
  have b := Submodule.finrank_mono hS
  omega

/-- **(Inv) for `n = 4`** (prose §4.3, with the swap `2 ↔ 3`): if `dim N_U = 2` and one of the
quotient maps has rank `ρ − 1`, then `dim U_* ≤ 3` and `dim ∑_x f_x(U_*) ≤ 1`. -/
theorem n4_inv (hN : finrank K (LinearMap.ker (fX alg (w 0))) = 2)
    (hc : finrank K (LinearMap.range (fX alg (w 0))) ≤
        finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 0)) + 1 ∨
      finrank K (LinearMap.range (fX alg (w 0))) ≤
        finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 1)) + 1) :
    finrank K (Ustar alg h1) ≤ 3 ∧
      finrank K (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)) ≤ 1 := by
  have ht : tRank (fun j => fX alg (w j)) + 1 ≤ finrank K (LinearMap.range (fX alg (w 0))) :=
    n4_common_line alg h1 hw hmax hr hN
  have hle0 : finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 0)) ≤
      tRank (fun j => fX alg (w j)) := finrank_range_quotF_le_tRank (fun j => fX alg (w j)) 0
  have hle1 : finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 1)) ≤
      tRank (fun j => fX alg (w j)) := finrank_range_quotF_le_tRank (fun j => fX alg (w j)) 1
  rcases hc with hc | hc
  · exact n4_inv_aux alg h1 hw hmax hr hN (by omega)
  · have hw'' := linearIndependent_swap hw
    have hmax'' : ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
        finrank K (LinearMap.range (starMap alg (![w 0, w 2, w 1] 0))) := hmax
    have hq : quotF (fun j => fX alg (![w 0, w 2, w 1] j)) 0 =
        quotF (fun j => fX alg (w j)) 1 := by
      simp only [quotF, Matrix.cons_val_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        Matrix.cons_val_one]
      rfl
    have hN'' : finrank K (LinearMap.ker (fX alg (![w 0, w 2, w 1] 0))) = 2 := hN
    have e1 : finrank K (LinearMap.range (quotF (fun j => fX alg (![w 0, w 2, w 1] j)) 0)) =
        finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 1)) := by rw [hq]; rfl
    have e2 : finrank K (LinearMap.range (fX alg (![w 0, w 2, w 1] 0))) =
        finrank K (LinearMap.range (fX alg (w 0))) := rfl
    have hc'' : finrank K (LinearMap.range
        (quotF (fun j => fX alg (![w 0, w 2, w 1] j)) 0)) + 1 =
        finrank K (LinearMap.range (fX alg (![w 0, w 2, w 1] 0))) := by
      omega
    exact n4_inv_aux alg h1 hw'' hmax'' hr hN'' hc''

end N4

end N4
end YangBounds

#print axioms YangBounds.N4.finrank_prod_submodule
#print axioms YangBounds.N4.mSpace_eq_inf
#print axioms YangBounds.N4.quotF_apply
#print axioms YangBounds.N4.quotF_eq_zero_iff
#print axioms YangBounds.N4.finrank_range_quotF_le_tRank
#print axioms YangBounds.N4.qRank_add_finrank_inf
#print axioms YangBounds.N4.disjoint_of_qRank_eq
#print axioms YangBounds.N4.disjoint_of_qRank_eq_two_mul
#print axioms YangBounds.N4.ker_quotF_eq_mSpace
#print axioms YangBounds.N4.ker_quotF_eq_mSpace_of_qRank_eq_two_mul
#print axioms YangBounds.N4.ker_le_mSpace
#print axioms YangBounds.N4.tRank_le
#print axioms YangBounds.N4.sCore_le_two_mul_finrank_ker
#print axioms YangBounds.N4.quotF_coupling
#print axioms YangBounds.N4.coupling_bound_disjoint
#print axioms YangBounds.N4.iSup_range_le_mSpace
#print axioms YangBounds.N4.map_mSpace_le_range
#print axioms YangBounds.N4.common_line
#print axioms YangBounds.N4.star_line_inv
#print axioms YangBounds.N4.star_invariance
#print axioms YangBounds.N4.fX_add
#print axioms YangBounds.N4.fX_smul
#print axioms YangBounds.N4.linearIndependent_swap
#print axioms YangBounds.N4.linearIndependent_shear
#print axioms YangBounds.N4.n4_coupling_bound
#print axioms YangBounds.N4.n4_coupling_bound_disjoint
#print axioms YangBounds.N4.n4_disjoint
#print axioms YangBounds.N4.n4_hZ
#print axioms YangBounds.N4.n4_hCB
#print axioms YangBounds.N4.n4_hCAB
#print axioms YangBounds.N4.n4_star_invariance
#print axioms YangBounds.N4.n4_sCore_eq
#print axioms YangBounds.N4.n4_delta_le_one_U
#print axioms YangBounds.N4.n4_common_line
#print axioms YangBounds.N4.n4_inv_aux
#print axioms YangBounds.N4.n4_inv
