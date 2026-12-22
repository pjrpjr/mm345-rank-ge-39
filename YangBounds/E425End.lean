module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.E425Profile

@[expose] public section

/-!
# `⟨4,2,5⟩`: the case balance and the final statement with Satz A and Satz C as
named hypotheses

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the case balance for `⟨4,2,5⟩` with Satz A and Satz C as named hypotheses
(`SatzA425`, `SatzC425`). Needed for the end theorems `yang_plus_one_all`, `plus_one_bundle`,
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425/E425End.lean` (stage E1 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Sources: `erkundung/chatgpt-425-geschlossene-beweisfassung.md` §§7–8 (Satz A, Satz C, case
balance), with Satz B replaced by Q1 (`erkundung/n2n/opus-bestandsaufnahme-lean-425.md` §2.4,
`erkundung/n2n/chatgpt-gegenlesung-q1-425.md` §5, table „Nach Q1“).

## The named hypotheses

The two theorems of the prose that are not formalized here are stated as Lean propositions.
They are hypotheses of the final statement, not axioms.

* `SatzA425At alg` (prose §7.1, profiles 5-4b and 5-6b with `D = 0`): a normal form of length
  31 with `dim D = 0`, `ρ = max_x rk F_x = 3` and `(l, h) ∈ {(5, 8), (6, 9)}` does not exist.
* `SatzC425At alg` (prose §7.3, only the profile 5-6b `(3,6,9,1)` with `dim D = 1`): a normal
  form of length 31 with `dim D = 1`, `ρ = 3`, `l = 6`, `h = 9` does not exist.

All quantities in them are independent of the completion: `dim D` (`commonKer`),
`ρ` as `IsGreatest` of the star ranks, `l = rk Lq`, `h = rk Hq` (Yang's `L`, `H` in the
standard completion). `δ` is not part of the hypotheses; `satzA425_profile` shows that under
its premises (`dim D = 0`) every completion with maximal `rk F_{w₁}` has `δ = 1` and the values
of `t`, `q` of the prose.

Each hypothesis comes in two strengths:

* `SatzA425`, `SatzC425` (**generic form**): only for the generic normal form `genAlgR alg` of
  a decomposition `alg` of length 31 without zero terms, over `GField K 3`. This is exactly
  what the final statement uses.
* `SatzA425NF`, `SatzC425NF` (**normal-form form**): for every normal form with (SN1), (SN2),
  (QuadPolar) of length 31 over an infinite field. It implies the generic form
  (`satzA425_of_NF`, `satzC425_of_NF`).

## Main results

* `n425_core`: a normal form of length 31 with (SN1), (SN2), (QuadPolar) for which `SatzA425At`
  and `SatzC425At` hold does not exist. Case balance: `s ≥ 2` by (K5) (`kernel_bound`),
  `s = 1` in 5-4b and 5-7 by Q1, `s = 1` in 5-6b by Satz C, `s = 0` by Satz A.
* `n425_rank`, `n425_rank_ge`: with `SatzA425` and `SatzC425`, every decomposition of
  `⟨4,2,5⟩` over every field has length at least 32, i.e. `32 ≤ R_K(⟨4,2,5⟩)`. Lengths `≤ 30`
  are excluded by Yang's Theorem 2 (`rank_four_two_five_ge`, main tree).

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace N425

open Module YangN4Haupt Rect Square N4
open YangN4Lemma13 (quotF)
open Lemma13Prime (sCore)

universe u

/-! ## The named hypotheses -/

section Hypotheses

variable {K : Type u} [Field K]

/-- **Satz A at a normal form** (prose §7.1: `ρ = 3`, `δ = 1`, `D = 0`; profiles 5-4b
`(3,5,8,1)` and 5-6b `(3,6,9,1)`): `dim D = 0`, `ρ = max_x rk F_x = 3` and
`(l, h) = (5, 8)` or `(6, 9)` lead to a contradiction. -/
def SatzA425At (alg : BilinearAlgorithm K 4 2 5 31) : Prop :=
  finrank K (commonKer alg) = 0 →
    IsGreatest (Set.range fun x => finrank K (LinearMap.range (starMap alg x))) 3 →
    (finrank K (LinearMap.range (Lq alg)) = 5 ∧ finrank K (LinearMap.range (Hq alg)) = 8) ∨
      (finrank K (LinearMap.range (Lq alg)) = 6 ∧ finrank K (LinearMap.range (Hq alg)) = 9) →
    False

/-- **Satz C for the profile 5-6b at a normal form** (prose §7.3, restricted to
`(ρ, l, h, δ) = (3, 6, 9, 1)` with `dim D = 1`): `dim D = 1`, `ρ = 3`, `l = 6`, `h = 9` lead
to a contradiction. The prose proves more (`dim D ≥ 1` and `l = 6`, also 5-7); here only the
case that Q1 leaves open is required. -/
def SatzC425At (alg : BilinearAlgorithm K 4 2 5 31) : Prop :=
  finrank K (commonKer alg) = 1 →
    IsGreatest (Set.range fun x => finrank K (LinearMap.range (starMap alg x))) 3 →
    finrank K (LinearMap.range (Lq alg)) = 6 →
    finrank K (LinearMap.range (Hq alg)) = 9 →
    False

end Hypotheses

/-- **Satz A, generic form**: for every field `K` and every decomposition of `⟨4,2,5⟩` of
length 31 without zero terms, `SatzA425At` holds at its generic normal form over
`GField K 3`. -/
def SatzA425 : Prop :=
  ∀ (K : Type u) [Field K] (alg : BilinearAlgorithm K 4 2 5 31), (∀ t, alg.alpha t ≠ 0) →
    SatzA425At (genAlgR alg)

/-- **Satz C for 5-6b, generic form**. -/
def SatzC425 : Prop :=
  ∀ (K : Type u) [Field K] (alg : BilinearAlgorithm K 4 2 5 31), (∀ t, alg.alpha t ≠ 0) →
    SatzC425At (genAlgR alg)

/-- **Satz A, normal-form form**: `SatzA425At` for every normal form of length 31 with (SN1),
(SN2), (QuadPolar) over an infinite field. -/
def SatzA425NF : Prop :=
  ∀ (K : Type u) [Field K] [Infinite K] (alg : BilinearAlgorithm K 4 2 5 31),
    SN1 alg → SN2 alg → QuadPolar alg → SatzA425At alg

/-- **Satz C for 5-6b, normal-form form**. -/
def SatzC425NF : Prop :=
  ∀ (K : Type u) [Field K] [Infinite K] (alg : BilinearAlgorithm K 4 2 5 31),
    SN1 alg → SN2 alg → QuadPolar alg → SatzC425At alg

/-- The normal-form form of Satz A implies the generic form. -/
theorem satzA425_of_NF (h : SatzA425NF.{u}) : SatzA425.{u} := fun K _ alg hα =>
  h (GField K 3) (genAlgR alg) (genSN1R alg hα) (genSN2R alg) (quadPolar_genAlgR alg)

/-- The normal-form form of Satz C implies the generic form. -/
theorem satzC425_of_NF (h : SatzC425NF.{u}) : SatzC425.{u} := fun K _ alg hα =>
  h (GField K 3) (genAlgR alg) (genSN1R alg hα) (genSN2R alg) (quadPolar_genAlgR alg)

/-! ## The premises of the hypotheses are the prose cases -/

section Premises

variable {K : Type u} [Field K] (alg : BilinearAlgorithm K 4 2 5 31) (h1 : SN1 alg)
  (h2 : SN2 alg) {w : Fin 3 → Fin 4 → K}
  (hw : LinearIndependent K (Fin.cons (Pi.single 0 1) w : Fin 4 → Fin 4 → K))
  (hmax : ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
    finrank K (LinearMap.range (starMap alg (w 0))))

include h1 h2 hw hmax

/-- **The case of Satz A** (prose §7.1): if `dim D = 0`, then for every completion with maximal
`rk F_{w₁}`: `ρ = 3`, `δ = 1`, and `(l, h, t, q) = (5, 8, 1, 2)` (5-4b) or `(6, 9, 2, 3)`
(5-6b). In particular the premises of `SatzA425At` hold as soon as `dim D = 0`. -/
theorem satzA425_profile (hs : finrank K (commonKer alg) = 0) :
    finrank K (LinearMap.range (fX alg (w 0))) = 3 ∧ sCore (fun j => fX alg (w j)) = 1 ∧
      ((finrank K (LinearMap.range (Lq alg)) = 5 ∧ finrank K (LinearMap.range (Hq alg)) = 8 ∧
          tRank (fun j => fX alg (w j)) = 1 ∧ qRank (fun j => fX alg (w j)) = 2) ∨
        (finrank K (LinearMap.range (Lq alg)) = 6 ∧ finrank K (LinearMap.range (Hq alg)) = 9 ∧
          tRank (fun j => fX alg (w j)) = 2 ∧ qRank (fun j => fX alg (w j)) = 3)) := by
  have hp := n425_profile alg h1 h2 le_rfl hw hmax
  obtain ⟨hp, st1, st2, st3, -, -⟩ := hp
  simp only [profiles425, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  omega

end Premises

/-! ## The case balance (prose §8 with Q1) -/

section Core

variable {K : Type u} [Field K]

/-- **The case balance at a normal form** (prose §8, table „Nach Q1“ of the Gegenlesung Q1):
a normal form of length 31 with (SN1), (SN2), (QuadPolar), for which Satz A and Satz C for
5-6b hold, does not exist.

For a completion with maximal `rk F_{w₁}`, the tuple `(s, ρ, l, h, δ)` is one of the eleven
rows (`n425_profile`). Then:
* `s = 2` (5-1, 5-2, 5-3, 5-4a, 5-5, 5-6a): (K5) `s + 6 ≤ m + 1 = 6` (`kernel_bound`);
* `s = 1` in 5-4b and 5-7: `t = 1`, `q = 2`, so Q1 (`q1_exclusion`);
* `s = 1` in 5-6b: `SatzC425At`;
* `s = 0` (5-4b, 5-6b): `SatzA425At`. -/
theorem n425_core (alg : BilinearAlgorithm K 4 2 5 31) (h1 : SN1 alg) (h2 : SN2 alg)
    (hQ : QuadPolar alg) (hA : SatzA425At alg) (hC : SatzC425At alg) : False := by
  obtain ⟨w, hw, hmax⟩ := exists_maxRank_completion alg
  have hp := n425_profile alg h1 h2 le_rfl hw hmax
  obtain ⟨hp, st1, st2, st3, -, -⟩ := hp
  have hρ := isGreatest_starRank_of_max alg hmax
  simp only [profiles425, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  -- `s ≥ 2`: (K5), the prose §5 (Dreierkette), here via (P_s)
  by_cases hs2 : 2 ≤ finrank K (commonKer alg)
  · have := kernel_bound alg h1 h2 hQ hs2
    omega
  -- `s = 0`: Satz A
  by_cases hs0 : finrank K (commonKer alg) = 0
  · have e : finrank K (LinearMap.range (fX alg (w 0))) = 3 := by omega
    rw [e] at hρ
    exact hA hs0 hρ (by omega)
  -- `s = 1`, profile 5-6b: Satz C
  by_cases h56 : finrank K (LinearMap.range (fX alg (w 0))) = 3 ∧
      finrank K (LinearMap.range (Lq alg)) = 6
  · have e : finrank K (LinearMap.range (fX alg (w 0))) = 3 := h56.1
    rw [e] at hρ
    exact hC (by omega) hρ h56.2 (by omega)
  -- `s = 1`, profiles 5-4b and 5-7: Q1
  exact q1_exclusion alg h1 h2 hQ hw (by omega) (by omega)

/-- **The case balance at the generic normal form**: with the generic forms of Satz A and
Satz C, a decomposition of `⟨4,2,5⟩` of length 31 without zero terms does not exist. -/
theorem n425_gen (hA : SatzA425.{u}) (hC : SatzC425.{u}) (alg : BilinearAlgorithm K 4 2 5 31)
    (hα : ∀ t, alg.alpha t ≠ 0) : False :=
  n425_core (genAlgR alg) (genSN1R alg hα) (genSN2R alg) (quadPolar_genAlgR alg)
    (hA K alg hα) (hC K alg hα)

end Core

/-! ## The final statement -/

section Final

variable {K : Type u} [Field K]

/-- **Final statement for `⟨4,2,5⟩`, relative to Satz A and Satz C for 5-6b**: over every
field, every decomposition of `⟨4,2,5⟩` has length at least 32. Zero terms are removed with
`removeZeroAlpha`; lengths `≤ 30` are excluded by Yang's Theorem 2 (`rank_four_two_five_ge`);
length 31 by `n425_gen`. -/
theorem n425_rank (hA : SatzA425.{u}) (hC : SatzC425.{u}) {r : ℕ}
    (alg : BilinearAlgorithm K 4 2 5 r) : 32 ≤ r := by
  by_contra hr
  obtain ⟨r', alg', hα, hle⟩ : ∃ (r' : ℕ) (alg' : BilinearAlgorithm K 4 2 5 r'),
      (∀ t, alg'.alpha t ≠ 0) ∧ r' ≤ r :=
    ⟨_, YangN3Teil2.removeZeroAlpha alg, YangN3Teil2.removeZeroAlpha_alpha_ne_zero alg,
      YangN3Teil2.removeZeroAlpha_length_le alg⟩
  have h31 : 31 ≤ r' := (rank_four_two_five_ge K).trans (tensorRank_le alg')
  obtain rfl : r' = 31 := by omega
  exact n425_gen hA hC alg' hα

/-- **Final statement as a rank bound**: with Satz A and Satz C for 5-6b (generic forms),
`32 ≤ R_K(⟨4,2,5⟩)` for every field `K`. -/
theorem n425_rank_ge (hA : SatzA425.{u}) (hC : SatzC425.{u}) (K : Type u) [Field K] :
    32 ≤ tensorRank K 4 2 5 :=
  le_tensorRank_iff.mpr fun _ alg => n425_rank hA hC alg

end Final

end N425
end YangBounds

#print axioms YangBounds.N425.satzA425_of_NF
#print axioms YangBounds.N425.satzC425_of_NF
#print axioms YangBounds.N425.satzA425_profile
#print axioms YangBounds.N425.n425_core
#print axioms YangBounds.N425.n425_gen
#print axioms YangBounds.N425.n425_rank
#print axioms YangBounds.N425.n425_rank_ge
