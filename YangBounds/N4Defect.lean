module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.N4Pencil

@[expose] public section

/-!
# `⟨4,2,m⟩`: defect balance (Def), pencil bound (BS), `δ ≤ 2` and `δ ≤ 1`

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the defect balance, the pencil bound and the bounds on `δ` for `⟨4,2,m⟩`.
Needed for the end theorems `yang_plus_one_all`, `stapleton_plus_one_all`, `plus_one_bundle`,
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-n4/N4Defect.lean` (stage 3 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Source: the proof proposal `erkundung/n2n/chatgpt-n4-beweisfassung.md`, §4.1, second and
third paragraph ((Def), (BS), `δ ≤ 2`), and §5.4 (exclusion of `δ = 2`, (D1)); the pencil
bound also in `erkundung/n2n/begleitchat-lesenotiz-n4-fastgleichheit.md`.

## Blocks, coordinate-free

For a family `f_1, f_2, f_3 : U → Q` (Lean: `f 0, f 1, f 2`) let `N = ker f_1`, `I = im f_1`,
`ρ = dim I`. For `i = 2, 3` (Lean: `j = 0, 1`, map `f j.succ`):
* `T_i = im B_i` corresponds, under `I ≃ P`, to `S_i = f_i(N) ⊆ I` (Lean:
  `(ker (f 0)).map (f j.succ)`), so `b_i = dim S_i` and `δ = dim (S_2 + S_3) = sCore f`;
* `R_i = im C_i` is the image of `f_i` modulo `I` (Lean: `range (quotF f j)`), so
  `c_i = rk f̄_i` and `q = dim (R_2 + R_3) = qRank f`;
* `C_i B_i = 0` is used as `f_1⁻¹(S_i) ⊆ ker f̄_i`, and `ker C_i = T_i` becomes
  `ker f̄_i = f_1⁻¹(S_i)`.

## Main results

* `defect_single`: `b_i + c_i ≤ ρ`, i.e. `ε_i = ρ − b_i − c_i ≥ 0`;
* `defect_balance` (Def): `δ + e_T = b_2 + b_3`, `q + e_R = c_2 + c_3` and
  `δ + q + (ε_2 + ε_3 + e_T + e_R) = 2ρ`;
* `defect_bound` (BS): `q + δ ≤ 2ρ` and `l + δ ≤ 3ρ`;
* `defect_eq_zero`: equality `q + δ = 2ρ` together with (MPmix) forces `δ = 0`
  (the argument of §5.4);
* `pencil_bound`, `pencil_eq_zero`: the same under the hypothesis that no combination of the
  `f_i` has larger rank than `f_1`, over an infinite field;
* `n4_pencil_bound`: (BS) for
  `f_j = f_{w_j}` on `U = Y/D` for a completion `(x₀, w_1, w_2, w_3)` with maximal `rk F_{w_1}`;
* `n4_delta_le_one`: (D1) `δ ≤ 1` for such a completion, with `r ≤ 6m + 1`;
* `exists_maxRank_completion`: a completion with maximal `rk F_{w_1}` exists.
-/

namespace YangBounds
namespace N4

open Module YangN4Haupt Rect Square
open YangN4Lemma13 (quotF)
open Lemma13Prime (sCore)

universe u v w

/-! ## Two small lemmas -/

section Small

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : Type w} [AddCommGroup Q] [Module K Q]

theorem iSup_fin_two (s : Fin 2 → Submodule K Q) : ⨆ j, s j = s 0 ⊔ s 1 :=
  le_antisymm (iSup_le fun j => by fin_cases j <;> simp) (sup_le (le_iSup s 0) (le_iSup s 1))

theorem range_sumMap_two (G : Fin 2 → V →ₗ[K] Q) :
    LinearMap.range (sumMap G) = LinearMap.range (G 0) ⊔ LinearMap.range (G 1) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    rw [sumMap_apply, Fin.sum_univ_two]
    exact Submodule.add_mem_sup ⟨u 0, rfl⟩ ⟨u 1, rfl⟩
  · intro z hz
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨x', rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨![x, x'], by simp [Fin.sum_univ_two]⟩

/-- For `S ⊆ im g`: `dim g⁻¹(S) = dim ker g + dim S`. -/
theorem finrank_comap_of_le_range [FiniteDimensional K V] (g : V →ₗ[K] Q) {S : Submodule K Q}
    (hS : S ≤ LinearMap.range g) :
    finrank K (S.comap g) = finrank K (LinearMap.ker g) + finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (g.domRestrict (S.comap g))
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_le hS,
    LinearMap.ker_domRestrict] at h
  have hle : LinearMap.ker g ≤ S.comap g := fun x hx => by
    simp only [Submodule.mem_comap, LinearMap.mem_ker.mp hx, Submodule.zero_mem]
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
  omega

end Small

/-! ## The defect balance -/

section Defect

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : Type w} [AddCommGroup Q] [Module K Q] [FiniteDimensional K V] [FiniteDimensional K Q]
  {f : Fin 3 → V →ₗ[K] Q}
  (hZ : ∀ j : Fin 2, (LinearMap.ker (f 0)).map (f j.succ) ≤ LinearMap.range (f 0))
  (hCB : ∀ (j : Fin 2) (n p : V), f 0 n = 0 → f 0 p = f j.succ n →
    f j.succ p ∈ LinearMap.range (f 0))

omit [FiniteDimensional K V] [FiniteDimensional K Q] in
include hCB in
/-- `C_i B_i = 0`, coordinate-free: `f_1⁻¹(f_i(N)) ⊆ ker f̄_i`. -/
theorem comap_le_ker_quotF (j : Fin 2) :
    ((LinearMap.ker (f 0)).map (f j.succ)).comap (f 0) ≤ LinearMap.ker (quotF f j) := by
  intro p hp
  obtain ⟨n, hn, hnp⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hp)
  rw [LinearMap.mem_ker, quotF, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact hCB j n p (LinearMap.mem_ker.mp hn) hnp.symm

include hZ hCB

omit [FiniteDimensional K Q] in
/-- **`ε_i ≥ 0`**: `b_i + c_i ≤ ρ` with `b_i = dim f_i(N)` and `c_i = rk f̄_i` (prose:
`T_i ⊆ ker C_i`, so `rk C_i ≤ ρ − b_i`). -/
theorem defect_single (j : Fin 2) :
    finrank K ((LinearMap.ker (f 0)).map (f j.succ)) +
        finrank K (LinearMap.range (quotF f j)) ≤ finrank K (LinearMap.range (f 0)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (quotF f j)
  have h2 := Submodule.finrank_mono (comap_le_ker_quotF hCB j)
  have h3 := finrank_comap_of_le_range (f 0) (hZ j)
  have h4 := LinearMap.finrank_range_add_finrank_ker (f 0)
  omega

omit [FiniteDimensional K Q] in
/-- **(Def)**, the exact defect balance (prose §4.1): with `b_i = dim f_i(N)`, `c_i = rk f̄_i`,
`e_T = dim (f_2(N) ∩ f_3(N))`, `e_R = dim (im f̄_2 ∩ im f̄_3)`, `ε_i = ρ − b_i − c_i`:
`b_i + c_i ≤ ρ`, `δ + e_T = b_2 + b_3`, `q + e_R = c_2 + c_3`, and
`δ + q + (ε_2 + ε_3 + e_T + e_R) = 2ρ`. -/
theorem defect_balance :
    finrank K ((LinearMap.ker (f 0)).map (f 1)) + finrank K (LinearMap.range (quotF f 0)) ≤
        finrank K (LinearMap.range (f 0)) ∧
      finrank K ((LinearMap.ker (f 0)).map (f 2)) + finrank K (LinearMap.range (quotF f 1)) ≤
        finrank K (LinearMap.range (f 0)) ∧
      sCore f + finrank K ((LinearMap.ker (f 0)).map (f 1) ⊓ (LinearMap.ker (f 0)).map (f 2) :
          Submodule K Q) =
        finrank K ((LinearMap.ker (f 0)).map (f 1)) +
          finrank K ((LinearMap.ker (f 0)).map (f 2)) ∧
      qRank f + finrank K (LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) : Submodule K _) =
        finrank K (LinearMap.range (quotF f 0)) + finrank K (LinearMap.range (quotF f 1)) ∧
      sCore f + qRank f +
          ((finrank K (LinearMap.range (f 0)) - finrank K ((LinearMap.ker (f 0)).map (f 1)) -
              finrank K (LinearMap.range (quotF f 0))) +
            (finrank K (LinearMap.range (f 0)) - finrank K ((LinearMap.ker (f 0)).map (f 2)) -
              finrank K (LinearMap.range (quotF f 1))) +
            finrank K ((LinearMap.ker (f 0)).map (f 1) ⊓ (LinearMap.ker (f 0)).map (f 2) :
              Submodule K Q) +
            finrank K (LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) : Submodule K _)) =
        2 * finrank K (LinearMap.range (f 0)) := by
  have h0 := defect_single hZ hCB 0
  have h1 := defect_single hZ hCB 1
  have hT : sCore f + finrank K ((LinearMap.ker (f 0)).map (f 1) ⊓
      (LinearMap.ker (f 0)).map (f 2) : Submodule K Q) =
      finrank K ((LinearMap.ker (f 0)).map (f 1)) +
        finrank K ((LinearMap.ker (f 0)).map (f 2)) := by
    unfold sCore
    rw [iSup_fin_two]
    exact Submodule.finrank_sup_add_finrank_inf_eq _ _
  have hR : qRank f + finrank K (LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) : Submodule K _) =
      finrank K (LinearMap.range (quotF f 0)) + finrank K (LinearMap.range (quotF f 1)) := by
    unfold qRank
    rw [range_sumMap_two]
    exact Submodule.finrank_sup_add_finrank_inf_eq _ _
  refine ⟨h0, h1, hT, hR, ?_⟩
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 h1
  omega

/-- **(BS)** (prose §4.1): `q + δ ≤ 2ρ` and `l + δ ≤ 3ρ`. -/
theorem defect_bound :
    qRank f + sCore f ≤ 2 * finrank K (LinearMap.range (f 0)) ∧
      finrank K (LinearMap.range (sumMap f)) + sCore f ≤
        3 * finrank K (LinearMap.range (f 0)) := by
  have h := (defect_balance hZ hCB).2.2.2.2
  have hl := finrank_range_sumMap_eq f
  omega

omit [FiniteDimensional K Q] in
/-- With `ε_i = 0`, `ker f̄_i = f_1⁻¹(f_i(N))` (prose §5.4: `ker C_i = T_i`). -/
theorem ker_quotF_eq (j : Fin 2)
    (hε : finrank K ((LinearMap.ker (f 0)).map (f j.succ)) +
      finrank K (LinearMap.range (quotF f j)) = finrank K (LinearMap.range (f 0))) :
    LinearMap.ker (quotF f j) = ((LinearMap.ker (f 0)).map (f j.succ)).comap (f 0) := by
  refine (Submodule.eq_of_le_of_finrank_eq (comap_le_ker_quotF hCB j) ?_).symm
  have ha := LinearMap.finrank_range_add_finrank_ker (quotF f j)
  have hb := finrank_comap_of_le_range (f 0) (hZ j)
  have hc := LinearMap.finrank_range_add_finrank_ker (f 0)
  omega

omit [FiniteDimensional K Q] in
/-- **Equality in (BS) forces `δ = 0`** (prose §5.4): if `q + δ = 2ρ` and (MPmix) holds, then
all four defects vanish, `ker f̄_i = f_1⁻¹(f_i(N))`, and (MPmix) gives
`f_3(N) ⊆ f_2(N)` and `f_2(N) ⊆ f_3(N)`; with `f_2(N) ∩ f_3(N) = 0` both are `0`. -/
theorem defect_eq_zero
    (hmix : ∀ n p₂ p₃ : V, f 0 n = 0 → f 0 p₂ = f 1 n → f 0 p₃ = f 2 n →
      f 1 p₃ + f 2 p₂ ∈ LinearMap.range (f 0))
    (heq : qRank f + sCore f = 2 * finrank K (LinearMap.range (f 0))) : sCore f = 0 := by
  obtain ⟨h0, h1, hT, hR, hD⟩ := defect_balance hZ hCB
  -- all four defects vanish
  have heT : finrank K ((LinearMap.ker (f 0)).map (f 1) ⊓ (LinearMap.ker (f 0)).map (f 2) :
      Submodule K Q) = 0 := by omega
  have heR : finrank K (LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) :
      Submodule K _) = 0 := by omega
  have hT0 : ((LinearMap.ker (f 0)).map (f 1) ⊓ (LinearMap.ker (f 0)).map (f 2) :
      Submodule K Q) = ⊥ := Submodule.finrank_eq_zero.mp heT
  have hR0 : (LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) : Submodule K _) = ⊥ :=
    Submodule.finrank_eq_zero.mp heR
  -- `ker f̄_i = f_1⁻¹(f_i(N))`
  have hk0 : LinearMap.ker (quotF f 0) = ((LinearMap.ker (f 0)).map (f 1)).comap (f 0) :=
    ker_quotF_eq hZ hCB 0 (by show finrank K ((LinearMap.ker (f 0)).map (f 1)) + _ = _; omega)
  have hk1 : LinearMap.ker (quotF f 1) = ((LinearMap.ker (f 0)).map (f 2)).comap (f 0) :=
    ker_quotF_eq hZ hCB 1 (by show finrank K ((LinearMap.ker (f 0)).map (f 2)) + _ = _; omega)
  -- (MPmix) and `e_R = 0`: both `f_2 n`, `f_3 n` lie in `f_2(N) ∩ f_3(N)`
  have hboth : ∀ n ∈ LinearMap.ker (f 0), f 1 n = 0 ∧ f 2 n = 0 := by
    intro n hn
    have hn' : f 0 n = 0 := LinearMap.mem_ker.mp hn
    obtain ⟨p₂, hp₂⟩ := hZ 0 ⟨n, hn, rfl⟩
    obtain ⟨p₃, hp₃⟩ := hZ 1 ⟨n, hn, rfl⟩
    have hp₂' : f 0 p₂ = f 1 n := hp₂
    have hp₃' : f 0 p₃ = f 2 n := hp₃
    have hm := hmix n p₂ p₃ hn' hp₂' hp₃'
    have hsum : quotF f 0 p₃ + quotF f 1 p₂ = 0 := by
      show (LinearMap.range (f 0)).mkQ (f 1 p₃) + (LinearMap.range (f 0)).mkQ (f 2 p₂) = 0
      rw [← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hm
    have hz3 : quotF f 0 p₃ = 0 := by
      have hmem : quotF f 0 p₃ ∈
          (LinearMap.range (quotF f 0) ⊓ LinearMap.range (quotF f 1) : Submodule K _) :=
        ⟨⟨p₃, rfl⟩, ⟨-p₂, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hsum).symm⟩⟩
      rw [hR0] at hmem
      exact (Submodule.mem_bot K).mp hmem
    have hz2 : quotF f 1 p₂ = 0 := by
      rw [hz3, zero_add] at hsum
      exact hsum
    have hm3 : p₃ ∈ ((LinearMap.ker (f 0)).map (f 1)).comap (f 0) := by
      rw [← hk0]
      exact LinearMap.mem_ker.mpr hz3
    have hm2 : p₂ ∈ ((LinearMap.ker (f 0)).map (f 2)).comap (f 0) := by
      rw [← hk1]
      exact LinearMap.mem_ker.mpr hz2
    rw [Submodule.mem_comap, hp₃'] at hm3
    rw [Submodule.mem_comap, hp₂'] at hm2
    have h2 : f 1 n ∈ ((LinearMap.ker (f 0)).map (f 1) ⊓ (LinearMap.ker (f 0)).map (f 2) :
        Submodule K Q) := ⟨⟨n, hn, rfl⟩, hm2⟩
    have h3 : f 2 n ∈ ((LinearMap.ker (f 0)).map (f 1) ⊓ (LinearMap.ker (f 0)).map (f 2) :
        Submodule K Q) := ⟨hm3, ⟨n, hn, rfl⟩⟩
    rw [hT0] at h2 h3
    exact ⟨(Submodule.mem_bot K).mp h2, (Submodule.mem_bot K).mp h3⟩
  have hbot : ∀ j : Fin 2, (LinearMap.ker (f 0)).map (f j.succ) = ⊥ := by
    intro j
    rw [eq_bot_iff]
    rintro _ ⟨n, hn, rfl⟩
    rw [Submodule.mem_bot]
    fin_cases j
    · exact (hboth n hn).1
    · exact (hboth n hn).2
  unfold sCore
  rw [iSup_eq_bot.mpr hbot, finrank_bot]

end Defect

/-! ## (BS) and `δ = 0` at equality, for a family with maximal first rank -/

section Max

variable {K : Type u} [Field K] [Infinite K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : Type w} [AddCommGroup Q] [Module K Q] [FiniteDimensional K V] [FiniteDimensional K Q]
  {f : Fin 3 → V →ₗ[K] Q} (hmax : ∀ γ, rkComb f γ ≤ finrank K (LinearMap.range (f 0)))
include hmax

theorem mp_hZ (j : Fin 2) : (LinearMap.ker (f 0)).map (f j.succ) ≤ LinearMap.range (f 0) :=
  (mp_single hmax j.succ).1

theorem mp_hCB (j : Fin 2) (n p : V) (hn : f 0 n = 0) (hp : f 0 p = f j.succ n) :
    f j.succ p ∈ LinearMap.range (f 0) :=
  (mp_single hmax j.succ).2 n p hn hp

/-- **(BS)** for a family with maximal first rank, over an infinite field:
`q + δ ≤ 2ρ`, `l + δ ≤ 3ρ`. -/
theorem pencil_bound :
    qRank f + sCore f ≤ 2 * finrank K (LinearMap.range (f 0)) ∧
      finrank K (LinearMap.range (sumMap f)) + sCore f ≤
        3 * finrank K (LinearMap.range (f 0)) :=
  defect_bound (mp_hZ hmax) (mp_hCB hmax)

/-- **Equality in (BS) forces `δ = 0`**, for a family with maximal first rank. -/
theorem pencil_eq_zero (heq : qRank f + sCore f = 2 * finrank K (LinearMap.range (f 0))) :
    sCore f = 0 :=
  defect_eq_zero (mp_hZ hmax) (mp_hCB hmax)
    (fun _ _ _ hn hp₂ hp₃ => mp_mix hmax 1 2 hn hp₂ hp₃) heq

end Max

/-! ## The decomposition: star maps and `f_x` along combinations -/

section Star

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- `F_{∑ γ_j w_j} = ∑ γ_j F_{w_j}`. -/
theorem starMap_sum {ι : Type*} [Fintype ι] (γ : ι → K) (w : ι → Fin (d + 1) → K) :
    starMap alg (∑ j, γ j • w j) = ∑ j, γ j • starMap alg (w j) := by
  simp only [starMap_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
    smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- `f_x` is linear in `x`: `f_{∑ γ_j w_j} = ∑ γ_j f_{w_j}`. -/
theorem fX_sum {ι : Type*} [Fintype ι] (γ : ι → K) (w : ι → Fin (d + 1) → K) :
    fX alg (∑ j, γ j • w j) = ∑ j, γ j • fX alg (w j) := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, fX_mk, starMap_sum, LinearMap.sum_apply,
    LinearMap.smul_apply]

/-- `im f_x = im F_x`. -/
theorem range_fX (x : Fin (d + 1) → K) : LinearMap.range (fX alg x) = LinearMap.range (starMap alg x) :=
  Submodule.range_liftQ _ _ _

variable {alg}

/-- If `w_1` has maximal star rank, no combination of the `F_{w_j}` has larger rank. -/
theorem rkComb_starFamily_le {w : Fin d → Fin (d + 1) → K} {j₀ : Fin d}
    (hmax : ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
      finrank K (LinearMap.range (starMap alg (w j₀)))) (γ : Fin d → K) :
    rkComb (fun j => starMap alg (w j)) γ ≤ finrank K (LinearMap.range (starMap alg (w j₀))) := by
  unfold rkComb
  rw [← starMap_sum]
  exact hmax _

/-- The same for the `f_{w_j}` on `U = Y/D`. -/
theorem rkComb_fXFamily_le {w : Fin d → Fin (d + 1) → K} {j₀ : Fin d}
    (hmax : ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
      finrank K (LinearMap.range (starMap alg (w j₀)))) (γ : Fin d → K) :
    rkComb (fun j => fX alg (w j)) γ ≤ finrank K (LinearMap.range (fX alg (w j₀))) := by
  unfold rkComb
  rw [← fX_sum, range_fX, range_fX]
  exact hmax _

end Star

/-! ## Existence of a completion with maximal first star rank -/

section Exists

variable {K : Type u} [Field K] {e m r : ℕ} (alg : BilinearAlgorithm K (e + 2) 2 m r)

/-- **A completion `(x₀, w_1, …)` with `rk F_{w_1} = max_x rk F_x` exists** (prose §2.1:
"wobei `x_1` … maximalrangig gewählt wird"). -/
theorem exists_maxRank_completion :
    ∃ w : Fin (e + 1) → Fin (e + 2) → K,
      LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin (e + 2) → Fin (e + 2) → K) ∧
        ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
          finrank K (LinearMap.range (starMap alg (w 0))) := by
  classical
  set s : Set ℕ := Set.range fun x => finrank K (LinearMap.range (starMap alg x)) with hs
  have hne : s.Nonempty := ⟨_, 0, rfl⟩
  have hbdd : BddAbove s := ⟨m, by
    rintro _ ⟨x, rfl⟩
    have := LinearMap.finrank_range_le (starMap alg x)
    rwa [Module.finrank_fin_fun] at this⟩
  obtain ⟨x₁, hx₁⟩ := Nat.sSup_mem hne hbdd
  have hle : ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
      finrank K (LinearMap.range (starMap alg x₁)) := fun x => by
    have h := le_csSup hbdd ⟨x, rfl⟩
    rw [← hx₁] at h
    exact h
  by_cases ht : Fin.tail x₁ = 0
  · -- every `F_x` has rank `0`; take any direction outside `K x₀`
    have h0 : starMap alg x₁ = 0 := by
      rw [starMap_eq_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : x₁ i.succ = 0 := congrFun ht i
      rw [this, zero_smul]
    set x : Fin (e + 2) → K := Pi.single 1 1
    have hx : Fin.tail x ≠ 0 := by
      intro h
      have := congrFun h 0
      simp [x, Fin.tail] at this
    obtain ⟨w, hw0, hw⟩ := exists_completion x hx
    refine ⟨w, hw, fun x' => ?_⟩
    have := hle x'
    rw [h0, LinearMap.range_zero, finrank_bot] at this
    omega
  · obtain ⟨w, hw0, hw⟩ := exists_completion x₁ ht
    exact ⟨w, hw, fun x => hw0 ▸ hle x⟩

end Exists

/-! ## The case `n = 4` -/

section N4

variable {K : Type u} [Field K] [Infinite K] {m r : ℕ} {alg : BilinearAlgorithm K 4 2 m r}
  {w : Fin 3 → Fin 4 → K}
  (hmax : ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
    finrank K (LinearMap.range (starMap alg (w 0))))
include hmax

/-- **(BS) on `U = Y/D`** (prose §4.1): `q ≤ 2ρ − δ`, `l ≤ 3ρ − δ`. -/
theorem n4_pencil_bound :
    let f := fun j => fX alg (w j)
    qRank f + sCore f ≤ 2 * finrank K (LinearMap.range (f 0)) ∧
      finrank K (LinearMap.range (sumMap f)) + sCore f ≤
        3 * finrank K (LinearMap.range (f 0)) :=
  pencil_bound (rkComb_fXFamily_le hmax)

/-- **(D1) `δ ≤ 1`** (prose §5.4): with `r ≤ 6m + 1`, for a completion with maximal
`rk F_{w_1}`. At `δ = 2` the two bounds for `l` coincide, `q + δ = 2ρ`, and equality in (BS)
forces `δ = 0`. -/
theorem n4_delta_le_one (h1 : SN1 alg) (hr : r ≤ 6 * m + 1)
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K)) :
    sCore (fun j => starMap alg (w j)) ≤ 1 := by
  have hm := rkComb_starFamily_le (alg := alg) (w := w) (j₀ := 0) hmax
  have hc := (n4_count alg h1 hr hw).1
  have hb := (pencil_bound (f := fun j => starMap alg (w j)) hm).2
  have hl := finrank_range_sumMap_eq (fun j => starMap alg (w j))
  have hz : qRank (fun j => starMap alg (w j)) + sCore (fun j => starMap alg (w j)) =
      2 * finrank K (LinearMap.range (starMap alg (w 0))) →
      sCore (fun j => starMap alg (w j)) = 0 :=
    pencil_eq_zero (f := fun j => starMap alg (w j)) hm
  beta_reduce at hc hb hl hz ⊢
  generalize sCore (fun j => starMap alg (w j)) = s at hc hb hz ⊢
  rw [hl] at hc hb
  by_contra h
  have h0 := hz (by omega)
  omega

end N4

/-! ## At the generic point -/

section Generic

variable {K : Type u} [Field K] {m r : ℕ}

instance infinite_GField : Infinite (GField K 3) :=
  Infinite.of_injective (algebraMap (GPoly K 3) (GField K 3))
    (IsFractionRing.injective (GPoly K 3) (GField K 3))

end Generic

end N4
end YangBounds

#print axioms YangBounds.N4.finrank_comap_of_le_range
#print axioms YangBounds.N4.defect_single
#print axioms YangBounds.N4.defect_balance
#print axioms YangBounds.N4.defect_bound
#print axioms YangBounds.N4.defect_eq_zero
#print axioms YangBounds.N4.pencil_bound
#print axioms YangBounds.N4.pencil_eq_zero
#print axioms YangBounds.N4.starMap_sum
#print axioms YangBounds.N4.fX_sum
#print axioms YangBounds.N4.rkComb_starFamily_le
#print axioms YangBounds.N4.rkComb_fXFamily_le
#print axioms YangBounds.N4.exists_maxRank_completion
#print axioms YangBounds.N4.n4_pencil_bound
#print axioms YangBounds.N4.n4_delta_le_one
