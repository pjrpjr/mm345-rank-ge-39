module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.N4Small
public import YangBounds.Statements

@[expose] public section

/-!
# `⟨4,2,5⟩`: the profile list at length 31 and the exclusion Q1

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the profile list at length 31 and the exclusion Q1 for `⟨4,2,5⟩`; first step
of the `⟨4,2,5⟩` chain. Needed for the end theorems `yang_plus_one_all`, `plus_one_bundle`,
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425/E425Profile.lean` (stage E1 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Sources: `erkundung/chatgpt-425-geschlossene-beweisfassung.md` §§2–3 (normal form, profile
list) and §5 (common kernel of dimension at least two), `erkundung/n2n/opus-bestandsaufnahme-lean-425.md`
§2.4 (the argument Q1) and `erkundung/n2n/chatgpt-gegenlesung-q1-425.md` §§2–5.

Everything here is about a normal form `alg : BilinearAlgorithm K 4 2 5 r` (`n = 4`, `m = 5`)
with (SN1), (SN2) and, for Q1, (QuadPolar), as in the package `paket-n4`. The quantities are
those of `paket-n4`: `s = dim D`, `U = Y/D`, `f_j = f_{w_j} : U → Q` for a completion
`(x₀, w₁, w₂, w₃)`, `ρ = rk f₁`, `δ = sCore f`, `l = rk L`, `h = rk H`, `t = tRank f`,
`q = qRank f`.

## Main results

* `profiles425`, `profile425_arith`: the eleven rows `(s, ρ, l, h, δ)` of the profile table of
  the prose §3 (nine numerical profiles, two of them with `dim D ∈ {0, 1}`), as the solutions in
  natural numbers of (Zahl), `δ ≤ 2 dim N_U`, (S_t), `q ≤ 2t`, `l = ρ + q`, `h ≤ l + 3` and
  `ρ ≥ 3` at `m = 5`.
* `n425_profile`: for every completion with maximal `rk F_{w₁}` of a normal form of length
  `r ≤ 31` with (SN1), (SN2), the tuple `(s, ρ, l, h, δ)` is one of these rows, with
  `l = rk Lq`, `h = rk Hq` (independent of the completion).
* `q1_exclusion` (Q1): `s ≥ 1` and `q = 2t` are incompatible at `m = 5`. The proof is the one of
  the prose: `q = 2t` gives `∑_x f_x(U_*) ⊆ I` (`n4_disjoint`), (Qmin) gives
  `dim ∑_x f_x(U_*) ≥ 10 − 5 = 5` (`n4_quad_min`), but `ρ ≤ dim U = 5 − s ≤ 4`.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace N425

open Module YangN4Haupt Rect Square N4
open YangN4Lemma13 (quotF)
open Lemma13Prime (sCore)

universe u

/-! ## The profile list (prose §3) -/

/-- **The profile table of the prose §3**, as rows `(s, ρ, l, h, δ)` with `s = dim D`:
5-1 to 5-4a, 5-4b with `s = 0` and `s = 1`, 5-5, 5-6a, 5-6b with `s = 0` and `s = 1`, 5-7. -/
def profiles425 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(2, 3, 3, 6, 0), (2, 3, 4, 7, 0), (2, 3, 5, 7, 0), (2, 3, 5, 8, 0),
    (0, 3, 5, 8, 1), (1, 3, 5, 8, 1),
    (2, 3, 6, 8, 0), (2, 3, 6, 9, 0),
    (0, 3, 6, 9, 1), (1, 3, 6, 9, 1),
    (1, 4, 6, 9, 0)]

/-- **Enumeration of the profiles** (prose §3, „Enumeration“ and the table): at `m = 5` and
`dim Q = 6`, the numbers `s = dim D`, `dim U = 5 − s`, `dim N_U = dim U − ρ`, `ρ`, `δ`, `l`,
`h`, `t`, `q` satisfying (Zahl), `δ ≤ 2 dim N_U`, (S_t), `q ≤ 2t`, `l = ρ + q`, Yang's (1)
`h ≤ l + 3` and Lemma 14 `ρ ≥ 3` form one of the eleven rows of `profiles425`.

Unlike the prose, `dim D` is not computed from `D = ker (N → Q²)` but read off from (Zahl) and
`δ ≤ 2 dim N_U` (as proposed in the Bestandsaufnahme §1.2). -/
theorem profile425_arith (s dU nU ρ δ l h t q : ℕ)
    (hdU : dU + s = 5) (hnU : ρ + nU = dU) (hρ3 : 3 ≤ ρ)
    (z1 : 3 * ρ + 2 * δ ≤ l + 6) (z2 : l ≤ 6) (z3 : s + ρ ≤ 5) (z4 : 5 ≤ s + ρ + 2 * δ)
    (z5 : nU ≤ 2 * δ) (hδn : δ ≤ 2 * nU)
    (st1 : 2 * ρ + δ + t ≤ h) (st2 : q ≤ 2 * t) (st3 : l = ρ + q) (hl3 : h ≤ l + 3) :
    (s, ρ, l, h, δ) ∈ profiles425 := by
  have hρ : ρ ≤ 4 := by omega
  have hδ : δ ≤ 1 := by omega
  have hl : 3 ≤ l := by omega
  have hh : h ≤ 9 := by omega
  have hh6 : 6 ≤ h := by omega
  have hs : s ≤ 2 := by omega
  interval_cases ρ <;> interval_cases δ <;> interval_cases l <;> interval_cases h <;>
    interval_cases s <;> first | (exfalso; omega) | simp [profiles425]

/-! ## The profile of a normal form -/

section NormalForm

variable {K : Type u} [Field K] {r : ℕ} (alg : BilinearAlgorithm K 4 2 5 r)

/-- `rk f_x = rk F_x`: passing to `U = Y/D` does not change the rank. -/
theorem finrank_range_fX_eq (x : Fin 4 → K) :
    finrank K (LinearMap.range (fX alg x)) = finrank K (LinearMap.range (starMap alg x)) := by
  rw [range_fX]

/-- **The profile of a normal form** (prose §3) at `m = 5`, length `r ≤ 31`: for every
completion `(x₀, w₁, w₂, w₃)` with maximal `rk F_{w₁}`, and `f_j = f_{w_j}`, the tuple
`(s, ρ, l, h, δ) = (dim D, rk f₁, rk Lq, rk Hq, sCore f)` is one of the rows of `profiles425`;
moreover (S_t), `q ≤ 2t`, `l = ρ + q`, `dim U + s = 5` and `ρ + dim N_U = dim U`. Here
`ρ = max_x rk F_x`, and `l`, `h`, `s` do not depend on the completion; `δ`, `t`, `q` are those
of `w`. -/
theorem n425_profile (h1 : SN1 alg) (h2 : SN2 alg) (hr : r ≤ 31)
    {w : Fin 3 → Fin 4 → K}
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K))
    (hmax : ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
      finrank K (LinearMap.range (starMap alg (w 0)))) :
    (finrank K (commonKer alg), finrank K (LinearMap.range (fX alg (w 0))),
        finrank K (LinearMap.range (Lq alg)), finrank K (LinearMap.range (Hq alg)),
        sCore (fun j => fX alg (w j))) ∈ profiles425 ∧
      2 * finrank K (LinearMap.range (fX alg (w 0))) + sCore (fun j => fX alg (w j)) +
          tRank (fun j => fX alg (w j)) ≤ finrank K (LinearMap.range (Hq alg)) ∧
      qRank (fun j => fX alg (w j)) ≤ 2 * tRank (fun j => fX alg (w j)) ∧
      finrank K (LinearMap.range (Lq alg)) =
        finrank K (LinearMap.range (fX alg (w 0))) + qRank (fun j => fX alg (w j)) ∧
      finrank K ((Fin 5 → K) ⧸ commonKer alg) + finrank K (commonKer alg) = 5 ∧
      finrank K (LinearMap.range (fX alg (w 0))) + finrank K (LinearMap.ker (fX alg (w 0))) =
        finrank K ((Fin 5 → K) ⧸ commonKer alg) := by
  have hr' : r ≤ 6 * 5 + 1 := by omega
  have hqr := n4_quotient_ranks alg hw
  dsimp only at hqr
  obtain ⟨hL, hH, -, -, -, hdU, -⟩ := hqr
  have eρ : finrank K (LinearMap.range (starMap alg (w 0))) =
      finrank K (LinearMap.range (fX alg (w 0))) := (finrank_range_fX_eq alg (w 0)).symm
  have eδ : sCore (fun j => starMap alg (w j)) = sCore (fun j => fX alg (w j)) :=
    (n4_sCore_eq alg hw).symm
  have el : finrank K (LinearMap.range (sumMap fun j => starMap alg (w j))) =
      finrank K (LinearMap.range (Lq alg)) := by
    rw [range_sumMap_starFamily alg hw]
  have eh : finrank K (LinearMap.range (skewExt (sumMap fun j => starMap alg (w j)))) =
      finrank K (LinearMap.range (Hq alg)) :=
    finrank_skewExt_starFamily alg hw
  have elf : finrank K (LinearMap.range (sumMap fun j => fX alg (w j))) =
      finrank K (LinearMap.range (Lq alg)) := by
    rw [hL]
  -- (Zahl)
  have hc := n4_count alg h1 hr' hw
  dsimp only at hc
  rw [eρ, eδ, el] at hc
  obtain ⟨z1, z2, z3, z4, z5⟩ := hc
  -- (1): `h ≤ l + 3`
  have hl3 := n4_h_le_l_add_three alg h1 hr' hw
  rw [eh, el] at hl3
  -- (S_t), `q ≤ 2t`, `l = ρ + q`
  obtain ⟨st1, -, st2, st3, -⟩ := n4_star alg (fun j => fX alg (w j))
  rw [hH] at st1
  rw [elf] at st3
  -- `δ ≤ 2 dim N_U`, rank–nullity
  have hδn : sCore (fun j => fX alg (w j)) ≤ 2 * finrank K (LinearMap.ker (fX alg (w 0))) :=
    sCore_le_two_mul_finrank_ker (fun j => fX alg (w j))
  have hrn := LinearMap.finrank_range_add_finrank_ker (fX alg (w 0))
  -- Lemma 14: `ρ ≥ 3`
  have hρmax : IsGreatest (Set.range fun x => finrank K (LinearMap.range (starMap alg x)))
      (finrank K (LinearMap.range (starMap alg (w 0)))) :=
    ⟨⟨w 0, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hmax x⟩
  have hρ3 : 3 ≤ finrank K (LinearMap.range (starMap alg (w 0))) :=
    lemma14 alg h1 h2 (by norm_num) ((isGreatest_starRank_iff alg _).mp hρmax)
  rw [eρ] at hρ3
  refine ⟨?_, st1, st2, st3, hdU, hrn⟩
  exact profile425_arith _ _ _ _ _ _ _ (tRank (fun j => fX alg (w j)))
    (qRank (fun j => fX alg (w j))) hdU hrn hρ3 z1 (by omega) z3 z4 z5 hδn st1 st2 st3 hl3

/-- `ρ = rk F_{w₁}` is the maximal star rank, as an `IsGreatest` statement. -/
theorem isGreatest_starRank_of_max {w : Fin 3 → Fin 4 → K}
    (hmax : ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
      finrank K (LinearMap.range (starMap alg (w 0)))) :
    IsGreatest (Set.range fun x => finrank K (LinearMap.range (starMap alg x)))
      (finrank K (LinearMap.range (fX alg (w 0)))) := by
  rw [finrank_range_fX_eq]
  exact ⟨⟨w 0, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hmax x⟩

/-! ## Q1 (Bestandsaufnahme §2.4, Gegenlesung Q1 §§3–5) -/

/-- **Q1** at `m = 5`: for every completion `w` (maximal rank is not needed), `s = dim D ≥ 1`
and `q = 2t` are incompatible.

Prose (Bestandsaufnahme §2.4): `q = 2t` gives disjoint images and `ker f̄₂ = ker f̄₃ = M`; the
coupling (C) gives `U_* ⊆ M`, hence `∑_i f_i(U_*) ⊆ I` and `dim ∑_i f_i(U_*) ≤ ρ`. (Qmin) gives
`dim ∑_i f_i(U_*) ≥ 10 − m = 5`. But `ρ ≤ dim U = 5 − s ≤ 4`. In Lean: `n4_disjoint` (the
first three steps, for every `q = 2t`), `n4_quad_min` ((Qmin) for `s ≥ 1`) and
`n4_quotient_ranks` (`dim U + s = 5`). -/
theorem q1_exclusion (h1 : SN1 alg) (h2 : SN2 alg) (hQ : QuadPolar alg)
    {w : Fin 3 → Fin 4 → K}
    (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K))
    (hs : 1 ≤ finrank K (commonKer alg))
    (hq : qRank (fun j => fX alg (w j)) = 2 * tRank (fun j => fX alg (w j))) : False := by
  have hd := Submodule.finrank_mono (n4_disjoint alg h1 hw hq).2
  have hqm := n4_quad_min alg h1 h2 hQ hs
  have hdU := (n4_quotient_ranks alg hw).2.2.2.2.2.1
  have hrn := LinearMap.finrank_range_add_finrank_ker (fX alg (w 0))
  omega

end NormalForm

end N425
end YangBounds

#print axioms YangBounds.N425.profile425_arith
#print axioms YangBounds.N425.n425_profile
#print axioms YangBounds.N425.isGreatest_starRank_of_max
#print axioms YangBounds.N425.q1_exclusion
