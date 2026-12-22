module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.T425Transporter

@[expose] public section

/-!
# `⟨4,2,5⟩`: transfer of `s`, `ρ`, `l`, `h` and the new choice of the base point

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: transfer of `s`, `ρ`, `l`, `h` to a new base point, used by `T425Generic.lean`
and `C425Satz.lean`. Needed for the end theorems `yang_plus_one_all`, `plus_one_bundle`,
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425/T425Transfer.lean` (stage E3 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Sources: `erkundung/chatgpt-425-geschlossene-beweisfassung.md` §2 (L1), §7.3 C2 („Falls
nötig, wird der Basispunkt hier neu gewählt. Dies lässt die Voraussetzungen `l = dim P − 5 = 6`
und `dim D = dim 𝔐(X) = 1` unverändert …“) and the remark after C6 („nur die
basispunktfreien Voraussetzungen von C [werden] transportiert; weder ein alter `ρ`- noch ein
alter `h`-Wert muss erhalten bleiben“); Bestandsaufnahme §1.1, §3 Schritt 1, §5 Punkt 1;
`erkundung/n2n/lean/paket-425/bericht-e1.md` §1.4.

## The premises of the hypotheses are base-point free

`SatzA425At alg` and `SatzC425At alg` (`E425End.lean`) have the premises `s`, `ρ`, `l`, `h`,
measured at the base point `e₀` of `alg`. Of these, `s = dim 𝔐(X)` and `l = dim P − 5` are
base-point free (`T425Transporter.lean`). `ρ` and `h` are not, but at length 31 they are
determined by `s` and `l`:

* `satzA425_premises`: under (SN1), (SN2), `s = 0` gives `ρ = 3` and `(l, h) ∈ {(5,8), (6,9)}`
  (profile list, `satzA425_profile`). So `SatzA425At alg ↔ (s ≠ 0)`.
* `satzC425_premises`: under (SN1), (SN2), (QuadPolar), `s = 1` and `l = 6` give `ρ = 3` and
  `h = 9`: the profile list leaves 5-6b and 5-7, and Q1 excludes 5-7. So
  `SatzC425At alg ↔ ¬(s = 1 ∧ l = 6)` (`satzC425At_iff`).

## Main results

* `satzC425_premises_rebase`: `s = 1` and `l = 6` carry over to an admissible base point
  `S e₀`, and there `ρ = 3`, `h = 9`.
* `exists_admissible`, `exists_admissible_not_mem`: over an infinite field there is an
  admissible point (`a(x₀)` without zero coordinate) outside the zero set of any nonzero
  polynomial function, or outside any proper subspace.
* `exists_rebase_not_mem`: the corresponding normal form at a new base point outside a proper
  subspace, with (SN1), (SN2), (QuadPolar).
* `satzC425NF_of_rebase_not_mem` (**the interface for Satz C**, used by `C425Satz.lean`): the
  normal-form form of Satz C from the statement at base points outside a proper subspace (such
  as `X′` of C2) that may depend on the normal form.

The other transfer statements of the origin (`satzA425At_of_rebase`, the `…_of_forall_rebase`
forms, `exists_rebase`, `exists_poly_not_mem`) were removed in the clean-up round.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace T425

open Module YangN4Haupt Rect Square N4 N425 Matrix
open Lemma13Prime (sCore)
open YangN3Teil2 (IsPolyFun IsNonzeroPolyFun)

universe u

/-! ## The premises at length 31 -/

section Premises

variable {K : Type u} [Field K] (alg : BilinearAlgorithm K 4 2 5 31) (h1 : SN1 alg)
  (h2 : SN2 alg)

include h1 h2

/-- **The premises of Satz A from `s = 0`**: `ρ = 3` and `(l, h) = (5, 8)` or `(6, 9)`. -/
theorem satzA425_premises (hs : finrank K (commonKer alg) = 0) :
    IsGreatest (Set.range fun x => finrank K (LinearMap.range (starMap alg x))) 3 ∧
      ((finrank K (LinearMap.range (Lq alg)) = 5 ∧ finrank K (LinearMap.range (Hq alg)) = 8) ∨
        (finrank K (LinearMap.range (Lq alg)) = 6 ∧ finrank K (LinearMap.range (Hq alg)) = 9)) := by
  obtain ⟨w, hw, hmax⟩ := exists_maxRank_completion alg
  have hρ := isGreatest_starRank_of_max alg hmax
  obtain ⟨e3, -, hlh⟩ := satzA425_profile alg h1 h2 hw hmax hs
  rw [e3] at hρ
  refine ⟨hρ, ?_⟩
  rcases hlh with ⟨a, b, -⟩ | ⟨a, b, -⟩
  · exact Or.inl ⟨a, b⟩
  · exact Or.inr ⟨a, b⟩

/-- **The premises of Satz C from `s = 1`, `l = 6`**: `ρ = 3` and `h = 9`. The profile list
leaves 5-6b `(3,6,9,1)` and 5-7 `(4,6,9,0)`; in 5-7 `t = 1`, `q = 2`, and Q1 excludes it. -/
theorem satzC425_premises (hQ : QuadPolar alg) (hs : finrank K (commonKer alg) = 1)
    (hl : finrank K (LinearMap.range (Lq alg)) = 6) :
    IsGreatest (Set.range fun x => finrank K (LinearMap.range (starMap alg x))) 3 ∧
      finrank K (LinearMap.range (Hq alg)) = 9 := by
  obtain ⟨w, hw, hmax⟩ := exists_maxRank_completion alg
  have hp := n425_profile alg h1 h2 le_rfl hw hmax
  obtain ⟨hp, st1, st2, st3, -, -⟩ := hp
  have hρ := isGreatest_starRank_of_max alg hmax
  simp only [profiles425, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  by_cases h3 : finrank K (LinearMap.range (fX alg (w 0))) = 3
  · rw [h3] at hρ
    exact ⟨hρ, by omega⟩
  · exfalso
    exact q1_exclusion alg h1 h2 hQ hw (by omega) (by omega)

/-- **Satz C for 5-6b is a statement about `s` and `l` alone**:
`SatzC425At alg ↔ (s = 1 → l = 6 → False)`. -/
theorem satzC425At_iff (hQ : QuadPolar alg) :
    SatzC425At alg ↔
      (finrank K (commonKer alg) = 1 → finrank K (LinearMap.range (Lq alg)) = 6 → False) := by
  constructor
  · intro hC hs hl
    obtain ⟨hρ, hh⟩ := satzC425_premises alg h1 h2 hQ hs hl
    exact hC hs hρ hl hh
  · intro h hs _ hl _
    exact h hs hl

end Premises

/-! ## Transfer to another admissible base point -/

section Transfer

variable {K : Type u} [Field K] (alg : BilinearAlgorithm K 4 2 5 31) (h1 : SN1 alg)
  (h2 : SN2 alg) {S : Matrix (Fin 4) (Fin 4) K} (hS : IsUnit S.det)
  (h1' : SN1 (rebase alg S hS))

include h1 h2 h1'

/-- **All four premises at the new base point** (Satz C for 5-6b): with `s = 1`, `l = 6` at
`e₀`, the new form has `s = 1`, `ρ = 3`, `l = 6`, `h = 9`. -/
theorem satzC425_premises_rebase (hQ : QuadPolar alg) (hs : finrank K (commonKer alg) = 1)
    (hl : finrank K (LinearMap.range (Lq alg)) = 6) :
    finrank K (commonKer (rebase alg S hS)) = 1 ∧
      IsGreatest (Set.range fun x =>
        finrank K (LinearMap.range (starMap (rebase alg S hS) x))) 3 ∧
      finrank K (LinearMap.range (Lq (rebase alg S hS))) = 6 ∧
      finrank K (LinearMap.range (Hq (rebase alg S hS))) = 9 := by
  have hs' : finrank K (commonKer (rebase alg S hS)) = 1 := by
    rw [finrank_commonKer_rebase alg h1 hS h1']; exact hs
  have hl' : finrank K (LinearMap.range (Lq (rebase alg S hS))) = 6 := by
    rw [finrank_Lq_rebase alg h1 hS h1']; exact hl
  obtain ⟨hρ, hh⟩ := satzC425_premises _ h1' (sn2_rebase alg hS h2)
    (quadPolar_rebase alg hS hQ) hs' hl'
  exact ⟨hs', hρ, hl', hh⟩

end Transfer

/-! ## Choice of an admissible base point -/

section Choice

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- Every linear form is a polynomial function. -/
theorem isPolyFun_dual (f : Module.Dual K (Fin (d + 1) → K)) : IsPolyFun (fun x => f x) := by
  classical
  exact IsPolyFun.of_linear _ (map_add f) (map_smul f)

/-- **Admissible points avoid any nonzero polynomial** (prose §2: „Die Einheitsbedingung ist
offen und nichtleer, weil jede `A_t ≠ 0`“): over an infinite field, under (SN1), for every
polynomial function `g` that does not vanish everywhere there is `x₀` with `g(x₀) ≠ 0`,
`x₀ 0 ≠ 0` and `a_t(x₀) ≠ 0` for all `t`. -/
theorem exists_admissible [Infinite K] (h1 : SN1 alg) {g : (Fin (d + 1) → K) → K}
    (hg : IsNonzeroPolyFun g) :
    ∃ x₀ : Fin (d + 1) → K, g x₀ ≠ 0 ∧ x₀ 0 ≠ 0 ∧ ∀ t, aform alg t x₀ ≠ 0 := by
  classical
  have ha : ∀ t ∈ (Finset.univ : Finset (Fin r)), IsNonzeroPolyFun (fun x => aform alg t x) :=
    fun t _ => ⟨isPolyFun_dual (aform alg t), _, (sn1_iff alg).mp h1 t⟩
  have hc : IsNonzeroPolyFun (fun x : Fin (d + 1) → K => x 0) :=
    ⟨IsPolyFun.coord 0, Pi.single 0 1, by simp⟩
  obtain ⟨-, x₀, hx₀⟩ := (hg.mul hc).mul (IsNonzeroPolyFun.prod Finset.univ ha)
  refine ⟨x₀, fun h => hx₀ (by simp [h]), fun h => hx₀ (by simp [h]), fun t h => hx₀ ?_⟩
  simp only [mul_eq_zero]
  exact Or.inr (Finset.prod_eq_zero (Finset.mem_univ t) h)

/-- **Admissible points outside a proper subspace** (prose C2: „Wähle `x₀` generisch außerhalb
`X′` und weiterhin mit `a(x₀)` invertierbar“). -/
theorem exists_admissible_not_mem [Infinite K] (h1 : SN1 alg)
    {V : Submodule K (Fin (d + 1) → K)} (hV : V ≠ ⊤) :
    ∃ x₀ : Fin (d + 1) → K, x₀ ∉ V ∧ x₀ ≠ 0 ∧ ∀ t, aform alg t x₀ ≠ 0 := by
  obtain ⟨f, hf, hfV⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hV)
    inferInstance
  have hg : IsNonzeroPolyFun (fun x => f x) := by
    refine ⟨isPolyFun_dual f, ?_⟩
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  obtain ⟨x₀, hgx, hx0, ha⟩ := exists_admissible alg h1 hg
  refine ⟨x₀, fun hx => hgx ?_, fun h => hx0 (by simp [h]), ha⟩
  have : f x₀ ∈ V.map f := ⟨x₀, hx, rfl⟩
  rw [hfV] at this
  exact (Submodule.mem_bot K).mp this

/-- **The normal form at a new admissible base point outside a proper subspace** (prose C2). -/
theorem exists_rebase_not_mem [Infinite K] (h1 : SN1 alg) (h2 : SN2 alg) (hQ : QuadPolar alg)
    {V : Submodule K (Fin (d + 1) → K)} (hV : V ≠ ⊤) :
    ∃ (S : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hS : IsUnit S.det),
      S *ᵥ Pi.single 0 1 ∉ V ∧ SN1 (rebase alg S hS) ∧ SN2 (rebase alg S hS) ∧
        QuadPolar (rebase alg S hS) := by
  obtain ⟨x₀, hxV, hx0, ha⟩ := exists_admissible_not_mem alg h1 hV
  obtain ⟨S, hS, hSe⟩ := exists_matrix_col0 x₀ hx0
  refine ⟨S, hS, by rw [hSe]; exact hxV, ?_, sn2_rebase alg hS h2, quadPolar_rebase alg hS hQ⟩
  rw [sn1_rebase_iff, hSe]
  exact ha

end Choice

/-! ## The interface for Satz A and Satz C -/

section Interface

variable {K : Type u} [Field K] [Infinite K] (alg : BilinearAlgorithm K 4 2 5 31) (h1 : SN1 alg)
  (h2 : SN2 alg) (hQ : QuadPolar alg)

include h1 h2 hQ

end Interface

/-- **The normal-form form of Satz C from a statement at base points outside a subspace**: if
for every normal form with (SN1), (SN2), (QuadPolar), `s = 1` and `l = 6` over an infinite field
there is a proper subspace `V` such that the normal form is impossible as soon as `e₀ ∉ V`,
then `SatzC425NF` holds (and hence, by `satzC425_of_NF`, the generic form `SatzC425`).

This is the shape of the prose C1–C6: `V = X′`, defined from the normal form; the argument is
run at a normal form whose base point lies outside `X′`. The premises `s = 1`, `l = 6` are
transported by `satzC425_premises_rebase`. -/
theorem satzC425NF_of_rebase_not_mem
    (hC : ∀ (K : Type u) [Field K] [Infinite K] (alg : BilinearAlgorithm K 4 2 5 31),
      SN1 alg → SN2 alg → QuadPolar alg → finrank K (commonKer alg) = 1 →
        finrank K (LinearMap.range (Lq alg)) = 6 →
        ∃ V : Submodule K (Fin 4 → K), V ≠ ⊤ ∧
          ∀ (S : Matrix (Fin 4) (Fin 4) K) (hS : IsUnit S.det), S *ᵥ Pi.single 0 1 ∉ V →
            SN1 (rebase alg S hS) → False) :
    SatzC425NF.{u} := by
  intro K _ _ alg h1 h2 hQ
  rw [satzC425At_iff alg h1 h2 hQ]
  intro hs hl
  obtain ⟨V, hV, hVS⟩ := hC K alg h1 h2 hQ hs hl
  obtain ⟨S, hS, hSV, h1', -, -⟩ := exists_rebase_not_mem alg h1 h2 hQ hV
  exact hVS S hS hSV h1'

end T425
end YangBounds

#print axioms YangBounds.T425.satzA425_premises
#print axioms YangBounds.T425.satzC425_premises
#print axioms YangBounds.T425.satzC425At_iff
#print axioms YangBounds.T425.satzC425_premises_rebase
#print axioms YangBounds.T425.exists_admissible
#print axioms YangBounds.T425.exists_admissible_not_mem
#print axioms YangBounds.T425.exists_rebase_not_mem
#print axioms YangBounds.T425.satzC425NF_of_rebase_not_mem
