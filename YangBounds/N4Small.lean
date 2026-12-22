module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.N4Branch
public import YangBounds.N4Large
public import YangBounds.YangN3Teil2

@[expose] public section

/-!
# `⟨4,2,m⟩` for `m = 6, 7, 8, 9`: the case analysis and the final statement

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the bound `6m + 2 ≤ R(⟨4,2,m⟩)` for every `m ≥ 6` (`n4_rank_ge_six`), the
case `n = 4`, `m ≥ 6` of `yang_plus_one_all` in `PlusOneFamilySolution.lean`; also imported by
`E425Profile.lean`. Needed for the end theorems `yang_plus_one_all`, `plus_one_bundle`, `rank_four_two_five_eq_32`
(`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-n4/N4Small.lean` (stage 5 there). Declarations that no end theorem
needs were removed in the clean-up round; sources, plans, tasks and stage names below refer to that
origin.

Source: the proof proposal `erkundung/n2n/chatgpt-n4-beweisfassung.md`, §§5–6 (the case
trees for `m = 6, …, 9`), with the case table of `erkundung/n2n/fable-gesamtlesung-n4.md`.

The case trees of the prose are replaced by one arithmetic lemma, `n4_small_arith`: the
inequalities collected for a completion with maximal `rk F_{w₁}` have no solution in natural
numbers for `6 ≤ m ≤ 9`. It is proved by `omega` after splitting `m`, `δ` and `dim N_U`.
Every hypothesis of the lemma is one of the proved inequalities of the package:

* (Zahl), `δ ≤ 1`, `δ ≤ 2 dim N_U`, (S_t), `q ≤ 2t`, `l = ρ + q`, `h ≤ l + 3`, (BS),
  `t ≤ ρ`, (K5), (HK) with (Qshort), `rk f̄_j ≤ t`, `q ≤ rk f̄₂ + rk f̄₃`;
* (Tline), `dim U_* ≤ dim U`, (P5), (SS/SS6), the disjoint-image bound, (Disj),
  (SI), (Inv) and (Qmin).

`n4_small_core` applies the lemma over an infinite field under (SN1), (SN2), (QuadPolar), (K5)
and (P5); `n4_small_gen` at the generic normal form of a decomposition without zero terms; and
`n4_rank_small` is the final statement: every decomposition of `⟨4,2,m⟩` over a field, for
`6 ≤ m ≤ 9`, has length at least `6m + 2`. Zero terms are removed with `removeZeroAlpha`.
`n4_rank_ge_small` is the same as a bound for `tensorRank`, and `n4_rank_ge_six` joins it with
`n4_rank_ge` of stage 4 (`m ≥ 10`) to `6m + 2 ≤ R_K(⟨4,2,m⟩)` for all `m ≥ 6`.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace N4

open Module YangN4Haupt Rect Square
open YangN4Lemma13 (quotF)
open Lemma13Prime (sCore)

universe u

/-- **The balance for `m = 6, …, 9`**: the collected inequalities have no solution. Variables:
`s = dim D`, `dU = dim U`, `nU = dim N_U`, `ρ`, `δ`, `l`, `h`, `t`, `q`, `c₀ = rk f̄₂`,
`c₁ = rk f̄₃`, `us = dim U_*`, `sg = dim ∑_x f_x(U_*)`. -/
theorem n4_small_arith (m s dU nU ρ δ l h t q c0 c1 us sg : ℕ)
    (hm6 : 6 ≤ m) (hm9 : m ≤ 9)
    (hdU : dU + s = m) (hnU : ρ + nU = dU)
    (z1 : 3 * ρ + 2 * δ ≤ l + 6) (z2 : l ≤ m + 1) (z3 : s + ρ ≤ m) (z4 : m ≤ s + ρ + 2 * δ)
    (z5 : nU ≤ 2 * δ) (hδ : δ ≤ 1) (hδn : δ ≤ 2 * nU)
    (st1 : 2 * ρ + δ + t ≤ h) (st2 : q ≤ 2 * t) (st3 : l = ρ + q)
    (hl3 : h ≤ l + 3) (bs : q + δ ≤ 2 * ρ) (ht : t ≤ ρ)
    (k5 : 2 ≤ s → s + 5 ≤ m) (hk : s + h ≤ 3 * dU)
    (hc0 : c0 ≤ t) (hc1 : c1 ≤ t) (hq : q ≤ c0 + c1)
    (tl : nU = 2 → t + 1 ≤ ρ)
    (hus : us ≤ dU) (p5 : 2 ≤ s → 5 ≤ us)
    (ss : us + 2 * q ≤ 3 * t + dU)
    (dsum : q = c0 + c1 → us + q ≤ dU + t)
    (dj : q = 2 * t → us + t ≤ dU ∧ sg ≤ ρ)
    (si : q = 2 * t → h ≤ 2 * ρ + δ + t → sg + t ≤ ρ)
    (inv : nU = 2 → ρ ≤ c0 + 1 ∨ ρ ≤ c1 + 1 → us ≤ 3 ∧ sg ≤ 1)
    (qmin : 1 ≤ s → 10 ≤ sg + m) : False := by
  have k5' : s < 2 ∨ s + 5 ≤ m := by
    by_cases h : 2 ≤ s <;> [exact Or.inr (k5 h); omega]
  have p5' : s < 2 ∨ 5 ≤ us := by
    by_cases h : 2 ≤ s <;> [exact Or.inr (p5 h); omega]
  have qmin' : s = 0 ∨ 10 ≤ sg + m := by
    by_cases h : 1 ≤ s <;> [exact Or.inr (qmin h); omega]
  have tl' : nU ≠ 2 ∨ t + 1 ≤ ρ := by
    by_cases h : nU = 2 <;> [exact Or.inr (tl h); exact Or.inl h]
  have dsum' : q ≠ c0 + c1 ∨ us + q ≤ dU + t := by
    by_cases h : q = c0 + c1 <;> [exact Or.inr (dsum h); exact Or.inl h]
  have dj' : q ≠ 2 * t ∨ (us + t ≤ dU ∧ sg ≤ ρ) := by
    by_cases h : q = 2 * t <;> [exact Or.inr (dj h); exact Or.inl h]
  have si' : q ≠ 2 * t ∨ 2 * ρ + δ + t < h ∨ sg + t ≤ ρ := by
    by_cases h1 : q = 2 * t
    · by_cases h2 : h ≤ 2 * ρ + δ + t
      · exact Or.inr (Or.inr (si h1 h2))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl h1
  have inv' : nU ≠ 2 ∨ (c0 + 1 < ρ ∧ c1 + 1 < ρ) ∨ (us ≤ 3 ∧ sg ≤ 1) := by
    by_cases h1 : nU = 2
    · by_cases h2 : ρ ≤ c0 + 1 ∨ ρ ≤ c1 + 1
      · exact Or.inr (Or.inr (inv h1 h2))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl h1
  clear k5 p5 qmin tl dsum dj si inv
  have hn : nU ≤ 2 := by omega
  interval_cases m <;> interval_cases δ <;> interval_cases nU <;> omega

section Core

variable {K : Type u} [Field K] [Infinite K] {m r : ℕ} (alg : BilinearAlgorithm K 4 2 m r)
  (h1 : SN1 alg)

/-- **The branch `m = 6, …, 9`** over an infinite field: a decomposition of `⟨4,2,m⟩` in normal
form with (SN1), (SN2), (QuadPolar), (K5) and (P5), of length `r ≤ 6m + 1`, does not exist. -/
theorem n4_small_core (h2 : SN2 alg) (hQ : QuadPolar alg) (hr : r ≤ 6 * m + 1)
    (hK5 : 2 ≤ finrank K (commonKer alg) → finrank K (commonKer alg) + 5 ≤ m)
    (hP5 : 2 ≤ finrank K (commonKer alg) → 5 ≤ finrank K (Ustar alg h1))
    (hm6 : 6 ≤ m) (hm9 : m ≤ 9) : False := by
  obtain ⟨w, hw, hmax⟩ : ∃ w : Fin 3 → Fin 4 → K,
      LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K) ∧
        ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
          finrank K (LinearMap.range (starMap alg (w 0))) :=
    exists_maxRank_completion alg
  -- the invariants on `U`
  have hqr := n4_quotient_ranks alg hw
  dsimp only at hqr
  obtain ⟨hL, hH, -, -, -, hdU, -⟩ := hqr
  have eρ : finrank K (LinearMap.range (starMap alg (w 0))) =
      finrank K (LinearMap.range (fX alg (w 0))) := by rw [range_fX]
  have eδ : sCore (fun j => starMap alg (w j)) = sCore (fun j => fX alg (w j)) :=
    (n4_sCore_eq alg hw).symm
  have el : finrank K (LinearMap.range (sumMap fun j => starMap alg (w j))) =
      finrank K (LinearMap.range (sumMap fun j => fX alg (w j))) := by
    rw [range_sumMap_starFamily alg hw, hL]
  have eh : finrank K (LinearMap.range (skewExt (sumMap fun j => starMap alg (w j)))) =
      finrank K (LinearMap.range (skewExt (sumMap fun j => fX alg (w j)))) := by
    rw [finrank_skewExt_starFamily alg hw, hH]
  -- (Zahl)
  have hc := n4_count alg h1 hr hw
  dsimp only at hc
  rw [eρ, eδ, el] at hc
  obtain ⟨z1, z2, z3, z4, z5⟩ := hc
  -- `δ ≤ 1`, `h ≤ l + 3`
  have hδ : sCore (fun j => fX alg (w j)) ≤ 1 := n4_delta_le_one_U alg h1 hw hmax hr
  have hl3 := n4_h_le_l_add_three alg h1 hr hw
  rw [eh, el] at hl3
  -- (S_t), `q ≤ 2t`, `l = ρ + q`
  obtain ⟨st1, -, st2, st3, -⟩ := n4_star alg (fun j => fX alg (w j))
  -- (BS)
  have hbs := (n4_pencil_bound hmax).1
  dsimp only at hbs
  have hrn := LinearMap.finrank_range_add_finrank_ker (fX alg (w 0))
  have ht : tRank (fun j => fX alg (w j)) ≤ finrank K (LinearMap.range (fX alg (w 0))) :=
    tRank_le (fun j => fX alg (w j)) (n4_hZ alg hmax)
  have hδn : sCore (fun j => fX alg (w j)) ≤
      2 * finrank K (LinearMap.ker (fX alg (w 0))) :=
    sCore_le_two_mul_finrank_ker (fun j => fX alg (w j))
  have hk := n4_hk_small alg h1 hw h2 hQ hm9
  have hc0 : finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 0)) ≤
      tRank (fun j => fX alg (w j)) := finrank_range_quotF_le_tRank (fun j => fX alg (w j)) 0
  have hc1 : finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 1)) ≤
      tRank (fun j => fX alg (w j)) := finrank_range_quotF_le_tRank (fun j => fX alg (w j)) 1
  have hqc : qRank (fun j => fX alg (w j)) ≤
      finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 0)) +
        finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 1)) :=
    Nat.le_of_add_right_le (qRank_add_finrank_inf (fun j => fX alg (w j))).le
  have hus : finrank K (Ustar alg h1) ≤ finrank K ((Fin m → K) ⧸ commonKer alg) :=
    Submodule.finrank_le _
  have ss := n4_coupling_bound alg h1 hw
  -- the conditional bounds
  have tl : finrank K (LinearMap.ker (fX alg (w 0))) = 2 →
      tRank (fun j => fX alg (w j)) + 1 ≤ finrank K (LinearMap.range (fX alg (w 0))) :=
    fun hN => n4_common_line alg h1 hw hmax hr hN
  have dsum : qRank (fun j => fX alg (w j)) =
      finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 0)) +
        finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 1)) →
      finrank K (Ustar alg h1) + qRank (fun j => fX alg (w j)) ≤
        finrank K ((Fin m → K) ⧸ commonKer alg) + tRank (fun j => fX alg (w j)) :=
    fun hqe => n4_coupling_bound_disjoint alg h1 hw
      (disjoint_of_qRank_eq (fun j => fX alg (w j)) hqe)
  have dj : qRank (fun j => fX alg (w j)) = 2 * tRank (fun j => fX alg (w j)) →
      finrank K (Ustar alg h1) + tRank (fun j => fX alg (w j)) ≤
          finrank K ((Fin m → K) ⧸ commonKer alg) ∧
        finrank K (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)) ≤
          finrank K (LinearMap.range (fX alg (w 0))) := by
    intro hqe
    obtain ⟨a, b⟩ := n4_disjoint alg h1 hw hqe
    have a' := Submodule.finrank_mono a
    have b' := Submodule.finrank_mono b
    have hM := tRank_add_finrank_mSpace (fun j => fX alg (w j))
    exact ⟨by omega, b'⟩
  have si : qRank (fun j => fX alg (w j)) = 2 * tRank (fun j => fX alg (w j)) →
      finrank K (LinearMap.range (skewExt (sumMap fun j => fX alg (w j)))) ≤
        2 * finrank K (LinearMap.range (fX alg (w 0))) + sCore (fun j => fX alg (w j)) +
          tRank (fun j => fX alg (w j)) →
      finrank K (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)) +
        tRank (fun j => fX alg (w j)) ≤ finrank K (LinearMap.range (fX alg (w 0))) :=
    fun hqe hh => n4_star_invariance alg h1 hw hmax hqe hh
  have inv : finrank K (LinearMap.ker (fX alg (w 0))) = 2 →
      finrank K (LinearMap.range (fX alg (w 0))) ≤
          finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 0)) + 1 ∨
        finrank K (LinearMap.range (fX alg (w 0))) ≤
          finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 1)) + 1 →
      finrank K (Ustar alg h1) ≤ 3 ∧
        finrank K (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)) ≤ 1 :=
    fun hN hcc => n4_inv alg h1 hw hmax hr hN hcc
  have qmin : 1 ≤ finrank K (commonKer alg) →
      10 ≤ finrank K (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)) +
        m :=
    n4_quad_min alg h1 h2 hQ
  exact n4_small_arith m (finrank K (commonKer alg)) (finrank K ((Fin m → K) ⧸ commonKer alg))
    (finrank K (LinearMap.ker (fX alg (w 0)))) (finrank K (LinearMap.range (fX alg (w 0))))
    (sCore (fun j => fX alg (w j))) (finrank K (LinearMap.range (sumMap fun j => fX alg (w j))))
    (finrank K (LinearMap.range (skewExt (sumMap fun j => fX alg (w j)))))
    (tRank (fun j => fX alg (w j))) (qRank (fun j => fX alg (w j)))
    (finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 0)))
    (finrank K (LinearMap.range (quotF (fun j => fX alg (w j)) 1)))
    (finrank K (Ustar alg h1))
    (finrank K (⨆ x, (Ustar alg h1).map (fX alg x) : Submodule K ((Fin r → K) ⧸ J alg)))
    hm6 hm9 hdU (by omega) z1 z2 z3 z4 z5 hδ hδn st1 st2 st3 hl3 hbs ht hK5 hk hc0 hc1
    hqc tl hus hP5 ss dsum dj si inv qmin

end Core

section Generic

variable {K : Type u} [Field K] {m r : ℕ}

/-- **The branch `m = 6, …, 9` at the generic normal form**: a decomposition of `⟨4,2,m⟩`
without zero terms has length `r ≥ 6m + 2`. -/
theorem n4_small_gen (alg : BilinearAlgorithm K 4 2 m r) (hα : ∀ t, alg.alpha t ≠ 0)
    (hm6 : 6 ≤ m) (hm9 : m ≤ 9) : 6 * m + 2 ≤ r := by
  by_contra hr
  exact n4_small_core (genAlgR alg) (genSN1R alg hα) (genSN2R alg) (quadPolar_genAlgR alg)
    (by omega) (n4_kernel_bound alg hα) (n4_P5 alg hα) hm6 hm9

/-- **Final statement for `m = 6, 7, 8, 9`**: over every field, every decomposition of
`⟨4,2,m⟩` with `6 ≤ m ≤ 9` has length at least `6m + 2`; in particular there is no
decomposition of length `6m + 1`. -/
theorem n4_rank_small (alg : BilinearAlgorithm K 4 2 m r) (hm6 : 6 ≤ m) (hm9 : m ≤ 9) :
    6 * m + 2 ≤ r := by
  have h := n4_small_gen (YangN3Teil2.removeZeroAlpha alg)
    (YangN3Teil2.removeZeroAlpha_alpha_ne_zero alg) hm6 hm9
  exact h.trans (YangN3Teil2.removeZeroAlpha_length_le alg)

/-- **Final statement for `m = 6, 7, 8, 9`, as a rank bound**: `6m + 2 ≤ R_K(⟨4,2,m⟩)`. -/
theorem n4_rank_ge_small (K : Type u) [Field K] (m : ℕ) (hm6 : 6 ≤ m) (hm9 : m ≤ 9) :
    6 * m + 2 ≤ tensorRank K 4 2 m :=
  le_tensorRank_iff.mpr fun _ alg => n4_rank_small alg hm6 hm9

/-- **Together with stage 4** (`n4_rank_ge`, `m ≥ 10`): for every field `K` and every `m ≥ 6`,
`6m + 2 ≤ R_K(⟨4,2,m⟩)`. -/
theorem n4_rank_ge_six (K : Type u) [Field K] (m : ℕ) (hm : 6 ≤ m) :
    6 * m + 2 ≤ tensorRank K 4 2 m := by
  rcases Nat.lt_or_ge m 10 with h | h
  · exact n4_rank_ge_small K m hm (by omega)
  · exact n4_rank_ge K m h

end Generic

end N4
end YangBounds

#print axioms YangBounds.N4.n4_small_arith
#print axioms YangBounds.N4.n4_small_core
#print axioms YangBounds.N4.n4_small_gen
#print axioms YangBounds.N4.n4_rank_small
#print axioms YangBounds.N4.n4_rank_ge_small
#print axioms YangBounds.N4.n4_rank_ge_six
