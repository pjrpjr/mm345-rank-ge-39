module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.N4Basis

@[expose] public section

/-!
# `⟨4,2,m⟩`: the quotient `U = Y/D`, the star bound (S_t) and the counting facts (Zahl)

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the quotient `U = Y/D`, the star bound and the counting facts for `⟨4,2,m⟩`.
Needed for the end theorems `yang_plus_one_all`, `stapleton_plus_one_all`, `plus_one_bundle`,
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-n4/N4Quotient.lean` (stage 2 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Source: the proof proposal `erkundung/n2n/chatgpt-n4-beweisfassung.md`, §2.2, last three
paragraphs (`U = Y/D`, `f_i`, `N_U`, `I`, `q`, `M`, `t`, the star image, (S_t), (S), (Zahl)).

## Abstract part (any field, any finite-dimensional `V`, `Q`)

For a family `F : Fin d → V → Q`:
* `kerD F = ⋂ ker F_i` (the prose `D`), and for a subspace `D ≤ kerD F` the maps
  `qF F D hD i : V/D → Q` with `F_i = f_i ∘ π` (the prose `f_i`);
* `kerD_qF`: for `D = kerD F` the `f_i` have common kernel `0`; `range_qF`: single ranks are
  kept; `range_sumMap_qF`, `range_skewExt_qF`: `im L` and
  `im H` are kept (prose "Die auf U³ induzierte Abbildung H̃ … hat Rang h");
* `ker_qF`, `finrank_ker_qF`: `N_U = N/D`, `dim N_U = dim N − dim D`; `sCore_qF`: `δ` is kept.

For a family `F : Fin (e + 2) → V → Q` with `F 0` in the role of the prose `F_1`:
* `I = range (F 0)`, `f̄_j = quotF F j` (the maps `F_{j+1}` modulo `I`),
  `mSpace F = ⋂_j ker f̄_j` (the prose `M`), `stackMap F = (f̄_j)_j` and `tRank F = rk stackMap`
  (the prose `t`), `qRank F = dim ∑_j im f̄_j` (the prose `q`);
* `tRank_add_finrank_mSpace`: `t = dim V − dim M`;
* `finrank_range_sumMap_eq`: `l = ρ + q`;
* `star_bound` (prose (S_t), `e = 1`): `2ρ + δ + t ≤ h`;
* `qRank_le_two_mul_tRank`: `q ≤ 2t` (`e = 1`); `star_bound_doubled` (prose (S)):
  `3ρ + 2δ + l ≤ 2h`;
* `finrank_ker_le` : `dim N ≤ s + (e + 1)·δ`.

## The quotient of the decomposition

`U = Y / commonKer alg` does not depend on a basis, and `fX alg x : U → Q` is induced by `F_x` for
every `x ∈ X`; for a completion these are the `qF` above.

## The case `n = 4`

`n4_quotient_ranks`, `n4_star`, `n4_count`: for a normalized decomposition of `⟨4,2,m⟩` with
`r ≤ 6m + 1` and every completion `(x₀, w_1, w_2, w_3)` of `x₀` to a basis, with
`F_j = F_{w_j}` and `f_j = f_{w_j}`: the ranks on `U` are those on `Y`, and
`2ρ + δ + t ≤ h`, `3ρ + 2δ + l ≤ 2h`, `3ρ + 2δ ≤ l + 6`, `l ≤ m + 1`,
`m − ρ − 2δ ≤ s ≤ m − ρ`, `dim N_U = dim U − ρ ≤ 2δ`.
Here `ρ = rk F_{w_1}` for the chosen completion; the maximality of `ρ` is not used.
-/

namespace YangBounds
namespace N4

open Module YangN4Haupt Rect Square
open YangN4Lemma13 (quotF)
open Lemma13Prime (sCore core_count_prime lemma13Prime_core)

universe u v w

/-! ## The quotient `U = V / D` -/

section QuotientFamily

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : Type w} [AddCommGroup Q] [Module K Q] {d : ℕ}

/-- The common kernel `D = ⋂_i ker F_i`. -/
def kerD (F : Fin d → V →ₗ[K] Q) : Submodule K V := ⨅ i, LinearMap.ker (F i)

theorem kerD_le (F : Fin d → V →ₗ[K] Q) (i : Fin d) : kerD F ≤ LinearMap.ker (F i) :=
  iInf_le _ i

theorem mem_kerD {F : Fin d → V →ₗ[K] Q} {y : V} : y ∈ kerD F ↔ ∀ i, F i y = 0 := by
  simp [kerD, Submodule.mem_iInf]

/-- **The maps `f_i : U = V/D → Q`** with `F_i = f_i ∘ π` (prose §2.2), for a subspace `D` of
the common kernel (in the application `D` is the common kernel). -/
noncomputable def qF (F : Fin d → V →ₗ[K] Q) (D : Submodule K V) (hD : D ≤ kerD F) (i : Fin d) :
    V ⧸ D →ₗ[K] Q :=
  D.liftQ (F i) (hD.trans (kerD_le F i))

variable {F : Fin d → V →ₗ[K] Q} {D : Submodule K V} (hD : D ≤ kerD F)
include hD

@[simp] theorem qF_mk (i : Fin d) (y : V) :
    qF F D hD i (Submodule.Quotient.mk y) = F i y := rfl

theorem qF_comp_mkQ (i : Fin d) : qF F D hD i ∘ₗ D.mkQ = F i :=
  D.liftQ_mkQ _ _

/-- For `D` the common kernel, the `f_i` have common kernel `0`. -/
theorem kerD_qF (hD' : kerD F ≤ D) : kerD (qF F D hD) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [mem_kerD] at hz
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hD' (mem_kerD.mpr fun i => hz i)

omit hD in
theorem range_comp_mkQ {N : Submodule K V} (G : V ⧸ N →ₗ[K] Q) :
    LinearMap.range (G ∘ₗ N.mkQ) = LinearMap.range G :=
  LinearMap.range_comp_of_range_eq_top _ (Submodule.range_mkQ N)

theorem range_qF (i : Fin d) : LinearMap.range (qF F D hD i) = LinearMap.range (F i) := by
  rw [← range_comp_mkQ, qF_comp_mkQ]

/-- `im L` is kept. -/
theorem range_sumMap_qF :
    LinearMap.range (sumMap (qF F D hD)) = LinearMap.range (sumMap F) := by
  let P : (Fin d → V) →ₗ[K] (Fin d → V ⧸ D) :=
    LinearMap.pi fun i => D.mkQ ∘ₗ LinearMap.proj i
  have hP : LinearMap.range P = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro u
    choose v hv using fun i => Submodule.mkQ_surjective D (u i)
    exact ⟨v, funext hv⟩
  rw [← LinearMap.range_comp_of_range_eq_top (sumMap (qF F D hD)) hP]
  congr 1
  refine LinearMap.ext fun u => ?_
  simp [P]

/-- `im H` is kept (prose: "Die auf U³ induzierte Abbildung H̃ … hat Rang h"). -/
theorem range_skewExt_qF :
    LinearMap.range (skewExt (sumMap (qF F D hD))) = LinearMap.range (skewExt (sumMap F)) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨cb, rfl⟩
    obtain ⟨hdiag, hskew⟩ := cb.2
    let o : V ⧸ D → V := Function.surjInv (Submodule.mkQ_surjective D)
    have ho : ∀ z, Submodule.Quotient.mk (o z) = z :=
      Function.surjInv_eq (Submodule.mkQ_surjective D)
    let c : Fin d → Fin d → V := fun i j =>
      if i < j then o (cb.1 i j) else if j < i then -o (cb.1 j i) else 0
    have hc : c ∈ skewSpace K V d := by
      refine ⟨fun i => by simp [c], fun i j => ?_⟩
      rcases lt_trichotomy i j with h | rfl | h
      · simp [c, h, h.not_gt]
      · simp [c]
      · simp [c, h, h.not_gt]
    have hmk : ∀ i j, (Submodule.Quotient.mk (c i j) : V ⧸ D) = cb.1 i j := by
      intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp [c, h, ho]
      · simp [c, hdiag]
      · simp only [c, h.not_gt, h, ite_false, ite_true, Submodule.Quotient.mk_neg, ho]
        rw [hskew j i]
    refine ⟨⟨c, hc⟩, ?_⟩
    funext i
    simp only [skewExt_apply, sumMap_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hmk i j, qF_mk]
  · rintro _ ⟨c, rfl⟩
    obtain ⟨hdiag, hskew⟩ := c.2
    refine ⟨⟨fun i j => Submodule.Quotient.mk (c.1 i j), fun i => by simp [hdiag i],
      fun i j => by simp [hskew i j]⟩, ?_⟩
    funext i
    simp only [skewExt_apply, sumMap_apply, qF_mk]

/-- `N_U = ker f_i = N/D`. -/
theorem ker_qF (i : Fin d) :
    LinearMap.ker (qF F D hD i) = (LinearMap.ker (F i)).map D.mkQ := by
  rw [qF, Submodule.ker_liftQ]

omit hD in
/-- `δ` is kept: `f_j(N_U) = F_j(N)`. -/
theorem sCore_qF {e : ℕ} {F : Fin (e + 2) → V →ₗ[K] Q} (hD : D ≤ kerD F) :
    sCore (qF F D hD) = sCore F := by
  have h : ∀ j : Fin (e + 1), (LinearMap.ker (qF F D hD 0)).map (qF F D hD j.succ) =
      (LinearMap.ker (F 0)).map (F j.succ) := fun j => by
    rw [ker_qF, ← Submodule.map_comp, qF_comp_mkQ]
  unfold sCore
  rw [iSup_congr h]

variable [FiniteDimensional K V]

/-- `dim N_U + dim D = dim N`. -/
theorem finrank_ker_qF (i : Fin d) :
    finrank K (LinearMap.ker (qF F D hD i)) + finrank K D = finrank K (LinearMap.ker (F i)) := by
  have h := YangN4Lemma13.finrank_map_add_finrank_inf_ker D.mkQ (LinearMap.ker (F i))
  rw [Submodule.ker_mkQ, inf_eq_right.mpr (hD.trans (kerD_le F i))] at h
  rw [ker_qF]
  exact h

omit hD in
/-- `dim U + dim D = dim V`. -/
theorem finrank_quot_add (D : Submodule K V) :
    finrank K (V ⧸ D) + finrank K D = finrank K V :=
  Submodule.finrank_quotient_add_finrank _

end QuotientFamily

/-! ## `I`, `M`, `t`, `q`, and the star bound -/

section Star

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : Type w} [AddCommGroup Q] [Module K Q] {d : ℕ}

/-- `u ↦ (f̄_{j+1}(u))_j`, the maps `F_{j+1}` modulo `I = im F_0`, stacked. -/
noncomputable def stackMap (F : Fin (d + 1) → V →ₗ[K] Q) :
    V →ₗ[K] (Fin d → Q ⧸ LinearMap.range (F 0)) :=
  LinearMap.pi (quotF F)

/-- The prose `M = ⋂_j ker f̄_{j+1}`. -/
def mSpace (F : Fin (d + 1) → V →ₗ[K] Q) : Submodule K V := ⨅ j, LinearMap.ker (quotF F j)

/-- The prose `t`: the rank of the stacked maps `f̄_{j+1}`. -/
noncomputable def tRank (F : Fin (d + 1) → V →ₗ[K] Q) : ℕ :=
  finrank K (LinearMap.range (stackMap F))

/-- The prose `q = dim ∑_j im f̄_{j+1}`. -/
noncomputable def qRank (F : Fin (d + 1) → V →ₗ[K] Q) : ℕ :=
  finrank K (LinearMap.range (sumMap (quotF F)))

theorem ker_stackMap (F : Fin (d + 1) → V →ₗ[K] Q) : LinearMap.ker (stackMap F) = mSpace F :=
  LinearMap.ker_pi _

/-- `t = dim V − dim M`. -/
theorem tRank_add_finrank_mSpace [FiniteDimensional K V] (F : Fin (d + 1) → V →ₗ[K] Q) :
    tRank F + finrank K (mSpace F) = finrank K V := by
  rw [tRank, ← ker_stackMap]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- `I ⊆ im L`. -/
theorem range_zero_le_range_sumMap (F : Fin (d + 1) → V →ₗ[K] Q) :
    LinearMap.range (F 0) ≤ LinearMap.range (sumMap F) := by
  classical
  rintro _ ⟨x, rfl⟩
  refine ⟨Pi.single 0 x, ?_⟩
  rw [sumMap_apply, Finset.sum_eq_single 0 (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- `(im L) mod I = ∑_j im f̄_{j+1}`. -/
theorem map_range_sumMap (F : Fin (d + 1) → V →ₗ[K] Q) :
    (LinearMap.range (sumMap F)).map (LinearMap.range (F 0)).mkQ =
      LinearMap.range (sumMap (quotF F)) := by
  have hmk0 : ∀ x, (LinearMap.range (F 0)).mkQ (F 0 x) = 0 := fun x =>
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  have hL : ∀ u : Fin (d + 1) → V,
      (LinearMap.range (F 0)).mkQ (sumMap F u) = sumMap (quotF F) (Fin.tail u) := fun u => by
    rw [sumMap_apply, Fin.sum_univ_succ, map_add, hmk0, zero_add, map_sum, sumMap_apply]
    rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨Fin.tail u, (hL u).symm⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨sumMap F (Fin.cons 0 v), ⟨_, rfl⟩, ?_⟩
    rw [hL, Fin.tail_cons]

/-- **`l = ρ + q`** (prose `q = l − ρ`). -/
theorem finrank_range_sumMap_eq [FiniteDimensional K Q] (F : Fin (d + 1) → V →ₗ[K] Q) :
    finrank K (LinearMap.range (sumMap F)) = finrank K (LinearMap.range (F 0)) + qRank F := by
  have h := YangN4Lemma13.finrank_map_add_finrank_inf_ker (LinearMap.range (F 0)).mkQ
    (LinearMap.range (sumMap F))
  rw [map_range_sumMap, Submodule.ker_mkQ,
    inf_eq_right.mpr (range_zero_le_range_sumMap F)] at h
  rw [qRank]
  omega

/-- For two maps, `rk H = rk (G_0, G_1)` (`H(c) = (G_1 c₀₁, −G_0 c₀₁)`). -/
theorem finrank_range_skewExt_two {Q' : Type w} [AddCommGroup Q'] [Module K Q']
    [FiniteDimensional K V] (G : Fin 2 → V →ₗ[K] Q') :
    finrank K (LinearMap.range (skewExt (sumMap G))) =
      finrank K (LinearMap.range (LinearMap.pi G)) := by
  let c : V → Fin 2 → Fin 2 → V := fun v => ![![0, v], ![-v, 0]]
  have hc : ∀ v, c v ∈ skewSpace K V 2 := fun v => by
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · fin_cases i <;> simp [c]
    · fin_cases i <;> fin_cases j <;> simp [c]
  let Θ : V →ₗ[K] skewSpace K V 2 :=
    { toFun := fun v => ⟨c v, hc v⟩
      map_add' := fun v v' => by
        apply Subtype.ext
        funext i j
        fin_cases i <;> fin_cases j <;> simp [c, add_comm]
      map_smul' := fun a v => by
        apply Subtype.ext
        funext i j
        fin_cases i <;> fin_cases j <;> simp [c] }
  have hΘ : LinearMap.range Θ = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨c', hd, hs⟩
    refine ⟨c' 0 1, Subtype.ext ?_⟩
    funext i j
    fin_cases i <;> fin_cases j
    · simp [Θ, c, hd 0]
    · simp [Θ, c]
    · simp [Θ, c, hs 0 1]
    · simp [Θ, c, hd 1]
  have hval : ∀ v, skewExt (sumMap G) (Θ v) = ![G 1 v, -G 0 v] := fun v => by
    funext i
    fin_cases i <;> simp [Θ, c, Fin.sum_univ_two]
  have hker : LinearMap.ker (skewExt (sumMap G) ∘ₗ Θ) = LinearMap.ker (LinearMap.pi G) := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, hval]
    constructor
    · intro h
      funext i
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      fin_cases i
      · simpa using h1
      · simpa using h0
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [LinearMap.pi_apply, Pi.zero_apply] at h0 h1
      funext i
      fin_cases i <;> simp [h0, h1]
  rw [← LinearMap.range_comp_of_range_eq_top (skewExt (sumMap G)) hΘ]
  have h1 := LinearMap.finrank_range_add_finrank_ker (skewExt (sumMap G) ∘ₗ Θ)
  have h2 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi G)
  rw [hker] at h1
  omega

variable [FiniteDimensional K Q]

/-- **(S_t)** (prose §2.2): with `ρ = rk F_0`, `δ = dim ∑_j F_{j+1}(ker F_0)` and `t`,
`2ρ + δ + t ≤ h`. -/
theorem star_bound [FiniteDimensional K V] (F : Fin 3 → V →ₗ[K] Q) :
    2 * finrank K (LinearMap.range (F 0)) + sCore F + tRank F ≤
      finrank K (LinearMap.range (skewExt (sumMap F))) := by
  have h := core_count_prime (e := 1) F
  rw [range_skewExt_l13, range_skewExt_l13, finrank_range_skewExt_two] at h
  exact h

omit [FiniteDimensional K Q] in
/-- `q ≤ 2t`. -/
theorem qRank_le_two_mul_tRank [FiniteDimensional K V] (F : Fin 3 → V →ₗ[K] Q) :
    qRank F ≤ 2 * tRank F := by
  have h := finrank_range_sumMap_le (quotF F)
  have hj : ∀ j, finrank K (LinearMap.range (quotF F j)) ≤ tRank F := fun j => by
    have : LinearMap.range (quotF F j) =
        (LinearMap.range (stackMap F)).map (LinearMap.proj j) := by
      rw [← LinearMap.range_comp]
      rfl
    rw [this]
    exact Submodule.finrank_map_le _ _
  rw [Fin.sum_univ_two] at h
  have := hj 0
  have := hj 1
  rw [qRank]
  omega

/-- **(S)** (prose §2.2): `3ρ + 2δ + l ≤ 2h`. -/
theorem star_bound_doubled (F : Fin 3 → V →ₗ[K] Q) :
    3 * finrank K (LinearMap.range (F 0)) + 2 * sCore F +
        finrank K (LinearMap.range (sumMap F)) ≤
      2 * finrank K (LinearMap.range (skewExt (sumMap F))) := by
  have h := lemma13Prime_core (e := 1) F
  rw [range_skewExt_l13, sumMap_l13] at h
  simpa using h

omit [FiniteDimensional K Q] in
/-- **`dim N ≤ s + (e + 1)·δ`** (prose (Zahl): `D` is the kernel of
`n ↦ (F_{j+1} n)_j` on `N`, with values in the `δ`-dimensional `∑_j F_{j+1}(N)`). -/
theorem finrank_ker_le [FiniteDimensional K V] {e : ℕ} (F : Fin (e + 2) → V →ₗ[K] Q) :
    finrank K (LinearMap.ker (F 0)) ≤ finrank K (kerD F) + (e + 1) * sCore F := by
  set N := LinearMap.ker (F 0) with hN
  set S : Submodule K Q := ⨆ j : Fin (e + 1), N.map (F j.succ) with hS
  have hmem : ∀ (j : Fin (e + 1)) (n : N), F j.succ n ∈ S := fun j n =>
    (le_iSup (fun j : Fin (e + 1) => N.map (F j.succ)) j) ⟨n, n.2, rfl⟩
  let ψ : N →ₗ[K] (Fin (e + 1) → S) :=
    LinearMap.pi fun j => ((F j.succ).domRestrict N).codRestrict S (hmem j)
  have hψ : ∀ n j, ((ψ n j : S) : Q) = F j.succ n := fun _ _ => rfl
  have hrange : finrank K (LinearMap.range ψ) ≤ (e + 1) * sCore F := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    exact le_rfl
  have hker : finrank K (LinearMap.ker ψ) ≤ finrank K (kerD F) := by
    have hle : (LinearMap.ker ψ).map N.subtype ≤ kerD F := by
      rintro _ ⟨n, hn, rfl⟩
      rw [mem_kerD]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact n.2
      · have := congrArg (fun z => ((z j : S) : Q)) (LinearMap.mem_ker.mp hn)
        simpa [hψ] using this
    have heq := (Submodule.equivMapOfInjective N.subtype N.injective_subtype
      (LinearMap.ker ψ)).finrank_eq
    rw [heq]
    exact Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  omega

end Star

/-! ## The quotient `U = Y/D` of the normalized decomposition, without a basis -/

section Objects

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

theorem commonKer_le_ker_starMap (x : Fin (d + 1) → K) :
    commonKer alg ≤ LinearMap.ker (starMap alg x) := by
  rw [commonKer_eq_iInf_starMap]
  exact iInf_le _ x

/-- **`f_x : U = Y/D → Q`**, induced by `F_x`, for every `x ∈ X` (prose §2.2: `F_i = f_i π`). -/
noncomputable def fX (x : Fin (d + 1) → K) :
    (Fin m → K) ⧸ commonKer alg →ₗ[K] (Fin r → K) ⧸ J alg :=
  (commonKer alg).liftQ (starMap alg x) (commonKer_le_ker_starMap alg x)

@[simp] theorem fX_mk (x : Fin (d + 1) → K) (y : Fin m → K) :
    fX alg x (Submodule.Quotient.mk y) = starMap alg x y := rfl

theorem commonKer_le_kerD_starFamily (w : Fin d → Fin (d + 1) → K) :
    commonKer alg ≤ kerD (fun j => starMap alg (w j)) := fun _ hy =>
  mem_kerD.mpr fun j => commonKer_le_ker_starMap alg (w j) hy

/-- The common kernel of a completion's star maps is `D`. -/
theorem kerD_starFamily {w : Fin d → Fin (d + 1) → K}
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin (d + 1) → Fin (d + 1) → K)) :
    kerD (fun j => starMap alg (w j)) = commonKer alg :=
  iInf_ker_starFamily alg hw

end Objects

/-! ## The case `n = 4` -/

section N4

variable {K : Type u} [Field K] {m r : ℕ} (alg : BilinearAlgorithm K 4 2 m r)
  {w : Fin 3 → Fin 4 → K}

/-- **Invariance on passing to `U = Y/D`** (prose §2.2): for every completion
`(x₀, w_1, w_2, w_3)`, with `f_j = f_{w_j} : U → Q`: the image of `L` and the rank of `H` on
`U` are those of `Lq`, `Hq`; `ρ`, `δ` on `U` are those on `Y`; the `f_j` have common kernel
`0`; `dim U + s = m` and `dim N_U + s = dim N`. -/
theorem n4_quotient_ranks
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K)) :
    let F := fun j => starMap alg (w j)
    let f := fun j => fX alg (w j)
    LinearMap.range (sumMap f) = LinearMap.range (Lq alg) ∧
      finrank K (LinearMap.range (skewExt (sumMap f))) =
        finrank K (LinearMap.range (Hq alg)) ∧
      LinearMap.range (f 0) = LinearMap.range (F 0) ∧
      sCore f = sCore F ∧
      kerD f = ⊥ ∧
      finrank K ((Fin m → K) ⧸ commonKer alg) + finrank K (commonKer alg) = m ∧
      finrank K (LinearMap.ker (f 0)) + finrank K (commonKer alg) =
        finrank K (LinearMap.ker (F 0)) := by
  intro F f
  have hD := commonKer_le_kerD_starFamily alg w
  have hf : f = qF F (commonKer alg) hD := rfl
  have hD' : kerD F ≤ commonKer alg := (kerD_starFamily alg hw).le
  rw [hf]
  refine ⟨?_, ?_, range_qF hD 0, sCore_qF hD, kerD_qF hD hD', ?_, finrank_ker_qF hD 0⟩
  · rw [range_sumMap_qF]
    exact range_sumMap_starFamily alg hw
  · rw [range_skewExt_qF]
    exact finrank_skewExt_starFamily alg hw
  · have h := finrank_quot_add (commonKer alg)
    rw [Module.finrank_fin_fun] at h
    exact h

/-- **(S_t) and (S) on `U`** (prose §2.2), for every family `f_1, f_2, f_3 : U → Q`, in
particular `f_j = f_{w_j}`: with `ρ = rk f_1`, `δ = dim (f_2(N_U) + f_3(N_U))`,
`t = rk (f̄_2, f̄_3) = dim U − dim M`, `q`, `l`, `h` on `U`. -/
theorem n4_star (f : Fin 3 → (Fin m → K) ⧸ commonKer alg →ₗ[K] (Fin r → K) ⧸ J alg) :
    2 * finrank K (LinearMap.range (f 0)) + sCore f + tRank f ≤
        finrank K (LinearMap.range (skewExt (sumMap f))) ∧
      tRank f + finrank K (mSpace f) = finrank K ((Fin m → K) ⧸ commonKer alg) ∧
      qRank f ≤ 2 * tRank f ∧
      finrank K (LinearMap.range (sumMap f)) = finrank K (LinearMap.range (f 0)) + qRank f ∧
      3 * finrank K (LinearMap.range (f 0)) + 2 * sCore f +
          finrank K (LinearMap.range (sumMap f)) ≤
        2 * finrank K (LinearMap.range (skewExt (sumMap f))) :=
  ⟨star_bound _, tRank_add_finrank_mSpace _, qRank_le_two_mul_tRank _,
    finrank_range_sumMap_eq _, star_bound_doubled _⟩

/-- **(Zahl)** (prose §2.2) for every completion `(x₀, w_1, w_2, w_3)`, with `ρ = rk F_{w_1}`,
`δ = dim (F_{w_2}(N) + F_{w_3}(N))`, `N = ker F_{w_1}`, `s = dim D`, `l`:
`3ρ + 2δ ≤ l + 6`, `l ≤ m + 1`, `s + ρ ≤ m ≤ s + ρ + 2δ`, `dim N_U ≤ 2δ`. -/
theorem n4_count (h1 : SN1 alg) (hr : r ≤ 6 * m + 1)
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K)) :
    let F := fun j => starMap alg (w j)
    3 * finrank K (LinearMap.range (F 0)) + 2 * sCore F ≤
        finrank K (LinearMap.range (sumMap F)) + 6 ∧
      finrank K (LinearMap.range (sumMap F)) ≤ m + 1 ∧
      finrank K (commonKer alg) + finrank K (LinearMap.range (F 0)) ≤ m ∧
      m ≤ finrank K (commonKer alg) + finrank K (LinearMap.range (F 0)) + 2 * sCore F ∧
      finrank K (LinearMap.ker (fX alg (w 0))) ≤ 2 * sCore F := by
  intro F
  have hD := kerD_starFamily alg hw
  have hS := star_bound_doubled F
  have hhl : finrank K (LinearMap.range (skewExt (sumMap F))) ≤
      finrank K (LinearMap.range (sumMap F)) + 3 := n4_h_le_l_add_three alg h1 hr hw
  have hKb := finrank_Kbar alg h1
  have hl : finrank K (LinearMap.range (sumMap F)) ≤ finrank K (Kbar alg) := by
    rw [range_sumMap_starFamily alg hw]
    exact Submodule.finrank_mono (range_Lq_le_Kbar alg)
  have hrn := LinearMap.finrank_range_add_finrank_ker (F 0)
  rw [Module.finrank_fin_fun] at hrn
  have hN := finrank_ker_le F
  rw [hD] at hN
  have hDN : finrank K (commonKer alg) ≤ finrank K (LinearMap.ker (F 0)) := by
    rw [← hD]
    exact Submodule.finrank_mono (kerD_le F 0)
  have hNU : finrank K (LinearMap.ker (fX alg (w 0))) + finrank K (commonKer alg) =
      finrank K (LinearMap.ker (F 0)) :=
    finrank_ker_qF (commonKer_le_kerD_starFamily alg w) 0
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end N4

end N4
end YangBounds

#print axioms YangBounds.N4.kerD_qF
#print axioms YangBounds.N4.range_sumMap_qF
#print axioms YangBounds.N4.range_skewExt_qF
#print axioms YangBounds.N4.finrank_ker_qF
#print axioms YangBounds.N4.sCore_qF
#print axioms YangBounds.N4.tRank_add_finrank_mSpace
#print axioms YangBounds.N4.finrank_range_sumMap_eq
#print axioms YangBounds.N4.finrank_range_skewExt_two
#print axioms YangBounds.N4.star_bound
#print axioms YangBounds.N4.qRank_le_two_mul_tRank
#print axioms YangBounds.N4.star_bound_doubled
#print axioms YangBounds.N4.finrank_ker_le
#print axioms YangBounds.N4.n4_quotient_ranks
#print axioms YangBounds.N4.n4_star
#print axioms YangBounds.N4.n4_count
