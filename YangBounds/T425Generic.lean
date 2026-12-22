module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.T425Transfer

@[expose] public section

/-!
# `⟨4,2,5⟩`: the A1 structure on the open set and genericity as nonvanishing of a
polynomial (R3)

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the A1 structure on the open set and genericity as nonvanishing of a
polynomial, used by `A425.lean`. Needed for the end theorems `yang_plus_one_all`, `plus_one_bundle`,
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425/T425Generic.lean` (stage E3 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Sources: `erkundung/n2n/opus-bestandsaufnahme-lean-425.md` §3 (R3, Schritt 1 and Schritt 2);
`erkundung/chatgpt-425-geschlossene-beweisfassung.md` §2 (L1), §7.1 A1.

## Planes

A plane `P₂ ⊆ X` is given by a spanning pair `(x₀, x₁)`; we write `P₂ = ⟨x₀, x₁⟩`. A pair is
**good** if `a(x₀)` has no zero coordinate (`x₀` is admissible) and `dim 𝔐(⟨x₀, x₁⟩) = 2`.
The pairs are the points `z ∈ K^{2×4}` (`z (0, ·) = x₀`, `z (1, ·) = x₁`, `pt z k`).

## Main results

* `a1_open` (**A1 structure on the open set**, Bestandsaufnahme §3 Schritt 1): at length 31
  with (SN1), (SN2) and `s = 0`, for every admissible `x₀` and every `x₁ ∉ K x₀`:
  `dim 𝔐(⟨x₀, x₁⟩) ≥ 2`, and if `dim 𝔐(⟨x₀, x₁⟩) = 2`, the products `μ ⊙ a(x)`
  (`μ ∈ 𝔐(⟨x₀, x₁⟩)`, `x ∈ X`) span exactly a line modulo `𝓑`. Maximality of `ρ` and a
  generic choice are not used; the profile list at the base point `x₀` gives both.
* `exists_poly_finrank_ker_le` (semicontinuity of the kernel dimension, polynomial form): for a
  family `T z` of linear maps with polynomial entries and a point `z₀` there is a polynomial
  function `G` with `G z₀ ≠ 0` and `dim ker T z ≤ dim ker T z₀` wherever `G z ≠ 0`.
* `exists_poly_good` (**R3, Bestandsaufnahme §3 Schritt 2**): at length 31 with (SN1), (SN2),
  `s = 0` there is a polynomial function `G` on `K^{2×4}` that does not vanish everywhere and
  such that every `z` with `G z ≠ 0` is a good pair; in particular `x₀, x₁` are independent and
  the A1 structure holds on `⟨x₀, x₁⟩` (`a1_of_poly`).

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace T425

open Module YangN4Haupt Rect Square N4 N425 Matrix
open Lemma13Prime (sCore)
open YangN3Teil2 (IsPolyFun IsNonzeroPolyFun)

universe u

/-! ## Products modulo `𝓑` -/

section Quotient

variable {K : Type u} [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- If `ker f = B`, then `f` and the quotient map by `B` have images of the same dimension. -/
theorem finrank_map_eq_of_ker {B : Submodule K V} {f : V →ₗ[K] W} (hf : LinearMap.ker f = B)
    (P : Submodule K V) : finrank K (P.map f) = finrank K (P.map B.mkQ) := by
  have hle : B ≤ LinearMap.ker f := hf.ge
  have hinj : Function.Injective (B.liftQ f hle) := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ hf.le
  have e : P.map f = (P.map B.mkQ).map (B.liftQ f hle) := by
    rw [← Submodule.map_comp, Submodule.liftQ_mkQ]
  rw [e]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

end Quotient

/-! ## `δ` as the product span at the base point -/

section Delta

variable {K : Type u} [Field K] (alg : BilinearAlgorithm K 4 2 5 31) (h1 : SN1 alg)

/-- The standard completion `e₁, e₂, e₃`. -/
def stdW (K : Type u) [Field K] : Fin 3 → Fin 4 → K := fun j => Pi.single j.succ 1

theorem stdW_linearIndependent :
    LinearIndependent K (Fin.cons (Pi.single 0 1) (stdW K) : Fin 4 → Fin 4 → K) := by
  classical
  have e : (Fin.cons (Pi.single 0 1) (stdW K) : Fin 4 → Fin 4 → K) = fun i => Pi.single i 1 := by
    funext i
    refine Fin.cases rfl (fun j => rfl) i
  rw [e]
  exact Pi.linearIndependent_single_one (Fin 4) K

include h1 in
/-- **`δ` is the product span modulo `𝓑`** (prose §3, last paragraph of „Sternabschätzung“):
for the standard completion, `sCore (F_{e₁}, F_{e₂}, F_{e₃})` is the dimension of
`⟨μ ⊙ a(x) : μ ∈ 𝔐(⟨e₀, e₁⟩), x ∈ X⟩` modulo `𝓑`. -/
theorem sCore_std_eq :
    sCore (fun j => starMap alg (stdW K j)) =
      finrank K ((prodSpan alg (Submodule.span K {(Pi.single 0 1 : Fin 4 → K),
        Pi.single 1 1})).map (Bsp alg).mkQ) := by
  set V₂ := Submodule.span K {(Pi.single 0 1 : Fin 4 → K), Pi.single 1 1} with hV₂
  have hV₂e : (Pi.single 0 1 : Fin 4 → K) ∈ V₂ := Submodule.subset_span (by simp)
  have hN : LinearMap.ker (starMap alg (stdW K 0)) = kerV alg V₂ := by
    rw [ker_starMap_eq_kerV]
    rfl
  rw [← finrank_map_eq_of_ker (ker_mulQ alg h1)]
  suffices heq : (⨆ j : Fin 2, (LinearMap.ker (starMap alg (stdW K 0))).map
      (starMap alg (stdW K j.succ)) : Submodule K ((Fin 31 → K) ⧸ J alg)) =
      (prodSpan alg V₂).map (mulQ alg) by
    show finrank K (⨆ j : Fin 2, (LinearMap.ker (starMap alg (stdW K 0))).map
      (starMap alg (stdW K j.succ)) : Submodule K ((Fin 31 → K) ⧸ J alg)) = _
    rw [heq]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j => ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [hN] at hy
    rw [starMap_eq_mulQ alg h1]
    refine ⟨_, Submodule.subset_span ⟨divU alg y, ?_, _, rfl⟩, rfl⟩
    rw [transp_eq_map alg h1 hV₂e]
    exact ⟨y, hy, rfl⟩
  · rw [prodSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨μ, hμ, x, rfl⟩, rfl⟩
    rw [transp_eq_map alg h1 hV₂e] at hμ
    obtain ⟨y, hy, rfl⟩ := hμ
    have hy0 : starMap alg (stdW K 0) y = 0 := by
      rw [← LinearMap.mem_ker, hN]
      exact hy
    show mulQ alg (divU alg y * aLin alg x) ∈ _
    rw [← starMap_eq_mulQ alg h1, starMap_eq_sum alg x, LinearMap.sum_apply, Fin.sum_univ_succ]
    have h0 : Fq alg 0 y = 0 := by
      rw [← starMap_single_succ]
      exact hy0
    simp only [LinearMap.smul_apply, h0, smul_zero, zero_add]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem j ⟨y, ?_, ?_⟩
    · exact LinearMap.mem_ker.mpr hy0
    · show starMap alg (Pi.single j.succ.succ 1) y = Fq alg j.succ y
      rw [starMap_single_succ]

end Delta

/-! ## The A1 structure on the open set -/

section A1

variable {K : Type u} [Field K] (alg : BilinearAlgorithm K 4 2 5 31) (h1 : SN1 alg)
  (h2 : SN2 alg) (hs : finrank K (commonKer alg) = 0)

include h1 h2 hs

/-- **A1 at the base point `e₀`**: with `s = 0`, `dim 𝔐(⟨e₀, e₁⟩) ≥ 2`, and if equality
holds, the product span of `𝔐(⟨e₀, e₁⟩)` modulo `𝓑` is a line. -/
theorem a1_base :
    2 ≤ finrank K (transp alg (Submodule.span K {(Pi.single 0 1 : Fin 4 → K), Pi.single 1 1}))
      ∧ (finrank K (transp alg (Submodule.span K {(Pi.single 0 1 : Fin 4 → K),
            Pi.single 1 1})) = 2 →
        finrank K ((prodSpan alg (Submodule.span K {(Pi.single 0 1 : Fin 4 → K),
          Pi.single 1 1})).map (Bsp alg).mkQ) = 1) := by
  obtain ⟨hρ, -⟩ := satzA425_premises alg h1 h2 hs
  have hp := finrank_transp_pair alg h1 (Pi.single 1 1)
  have hle : finrank K (LinearMap.range (starMap alg (Pi.single 1 1))) ≤ 3 :=
    hρ.2 ⟨_, rfl⟩
  refine ⟨by omega, fun h2' => ?_⟩
  have h3 : finrank K (LinearMap.range (starMap alg (stdW K 0))) = 3 := by
    show finrank K (LinearMap.range (starMap alg (Pi.single 1 1))) = 3
    omega
  have hmax : ∀ x, finrank K (LinearMap.range (starMap alg x)) ≤
      finrank K (LinearMap.range (starMap alg (stdW K 0))) := by
    intro x
    rw [h3]
    exact hρ.2 ⟨x, rfl⟩
  obtain ⟨-, hδ, -⟩ := satzA425_profile alg h1 h2 stdW_linearIndependent hmax hs
  rw [n4_sCore_eq alg stdW_linearIndependent, sCore_std_eq alg h1] at hδ
  exact hδ

/-- **The A1 structure on the open set** (Bestandsaufnahme §3 Schritt 1; prose §7.1 A1 for
generic planes): at length 31 with (SN1), (SN2) and `s = dim 𝔐(X) = 0`, for every admissible
`x₀` and every `x₁` independent of `x₀`, `P₂ = ⟨x₀, x₁⟩` satisfies `dim 𝔐(P₂) ≥ 2`, and if
`dim 𝔐(P₂) = 2`, then `⟨μ ⊙ a(x) : μ ∈ 𝔐(P₂), x ∈ X⟩` is a line modulo `𝓑`. -/
theorem a1_open (x₀ x₁ : Fin 4 → K) (hx₀ : ∀ t, aform alg t x₀ ≠ 0)
    (hind : LinearIndependent K ![x₀, x₁]) :
    2 ≤ finrank K (transp alg (Submodule.span K {x₀, x₁})) ∧
      (finrank K (transp alg (Submodule.span K {x₀, x₁})) = 2 →
        finrank K ((prodSpan alg (Submodule.span K {x₀, x₁})).map (Bsp alg).mkQ) = 1) := by
  obtain ⟨S, hS, hS0, hS1⟩ := exists_matrix_col01 x₀ x₁ hind
  have h1' : SN1 (rebase alg S hS) := by
    rw [sn1_rebase_iff, hS0]
    exact hx₀
  have h2' := sn2_rebase alg hS h2
  have hs' : finrank K (commonKer (rebase alg S hS)) = 0 := by
    rw [finrank_commonKer_rebase alg h1 hS h1']
    exact hs
  have hmap : (Submodule.span K {(Pi.single 0 1 : Fin 4 → K), Pi.single 1 1}).map
      (Matrix.mulVecLin S) = Submodule.span K {x₀, x₁} := by
    rw [Submodule.map_span, Set.image_pair, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      hS0, hS1]
  have hb := a1_base _ h1' h2' hs'
  rw [transp_rebase, prodSpan_rebase, hmap, Bsp_rebase] at hb
  exact hb

end A1

/-! ## Semicontinuity of the kernel dimension as nonvanishing of a polynomial -/

section Semicontinuity

variable {K : Type u} [Field K] {σ : Type*} {V W : Type*} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W]

/-- **Lower semicontinuity of the rank, polynomially**: let `T z : V → W` be linear maps whose
entries are polynomial functions of `z` (`f (T z v)` is a polynomial function for every `v` and
every linear form `f`). Then for every `z₀` there is a polynomial function `G` with
`G z₀ ≠ 0` such that `dim ker T z ≤ dim ker T z₀` wherever `G z ≠ 0`.

`G z` is the determinant of `ψ ∘ T z ∘ ι : C → C`, where `C` is a complement of `ker T z₀` and
`ψ` a left inverse of `T z₀ ∘ ι`. -/
theorem exists_poly_finrank_ker_le (T : (σ → K) → V →ₗ[K] W)
    (hT : ∀ (v : V) (f : Module.Dual K W), IsPolyFun (fun z => f (T z v))) (z₀ : σ → K) :
    ∃ G : (σ → K) → K, IsPolyFun G ∧ G z₀ ≠ 0 ∧
      ∀ z, G z ≠ 0 → finrank K (LinearMap.ker (T z)) ≤ finrank K (LinearMap.ker (T z₀)) := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T z₀))
  have hker : LinearMap.ker (T z₀ ∘ₗ C.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv' : (v : V) ∈ LinearMap.ker (T z₀) ⊓ C := ⟨LinearMap.mem_ker.mpr hv, v.2⟩
    rw [hC.disjoint.eq_bot] at hv'
    exact Subtype.ext ((Submodule.mem_bot K).mp hv')
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  let E : (σ → K) → C →ₗ[K] C := fun z => ψ ∘ₗ T z ∘ₗ C.subtype
  let b := Module.finBasis K C
  let G : (σ → K) → K := fun z => (LinearMap.toMatrix b b (E z)).det
  have hG : IsPolyFun G := by
    have h := IsPolyFun.det (σ := σ) (fun i j z => LinearMap.toMatrix b b (E z) i j)
      (fun i j => by
        simp only [LinearMap.toMatrix_apply]
        exact hT _ ((b.coord i) ∘ₗ ψ))
    exact h
  refine ⟨G, hG, ?_, ?_⟩
  · have hE : E z₀ = LinearMap.id := hψ
    simp [G, hE]
  · intro z hz
    have hdet : IsUnit (LinearMap.det (E z)) := by
      rw [← LinearMap.det_toMatrix b]
      exact isUnit_iff_ne_zero.mpr hz
    have hinj : Function.Injective (E z) :=
      ((Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr hdet)).1
    have hdisj : LinearMap.ker (T z) ⊓ C = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨hv, hvC⟩
      have : E z ⟨v, hvC⟩ = 0 := by
        show ψ (T z v) = 0
        rw [LinearMap.mem_ker.mp hv, map_zero]
      have h0 := hinj (this.trans (map_zero (E z)).symm)
      exact (Submodule.mem_bot K).mpr (congrArg Subtype.val h0)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (T z)) C
    rw [hdisj, finrank_bot] at hsup
    have hle := Submodule.finrank_le (LinearMap.ker (T z) ⊔ C)
    have hcompl := Submodule.finrank_add_eq_of_isCompl hC
    omega

end Semicontinuity

/-! ## R3: good planes form a nonempty Zariski-open set -/

section R3

variable {K : Type u} [Field K]

/-- The two points of `z ∈ K^{2×4}`. -/
def pt (z : Fin 2 × Fin 4 → K) (k : Fin 2) : Fin 4 → K := fun i => z (k, i)

/-- A pair with prescribed points. -/
def ofPair (x₀ x₁ : Fin 4 → K) : Fin 2 × Fin 4 → K := fun p => ![x₀, x₁] p.1 p.2

omit [Field K] in
theorem pt_ofPair_zero (x₀ x₁ : Fin 4 → K) : pt (ofPair x₀ x₁) 0 = x₀ := rfl

omit [Field K] in
theorem pt_ofPair_one (x₀ x₁ : Fin 4 → K) : pt (ofPair x₀ x₁) 1 = x₁ := rfl

variable {r : ℕ} (alg : BilinearAlgorithm K 4 2 5 r)

/-- `T z : μ ↦ ([μ ⊙ a(x₀)], [μ ⊙ a(x₁)]) ∈ (F^r/𝓑)²`; its kernel is `𝔐(⟨x₀, x₁⟩)`. -/
def pairMap (z : Fin 2 × Fin 4 → K) :
    (Fin r → K) →ₗ[K] ((Fin r → K) ⧸ Bsp alg) × ((Fin r → K) ⧸ Bsp alg) :=
  LinearMap.prod ((Bsp alg).mkQ ∘ₗ (LinearMap.mul K (Fin r → K)).flip (aLin alg (pt z 0)))
    ((Bsp alg).mkQ ∘ₗ (LinearMap.mul K (Fin r → K)).flip (aLin alg (pt z 1)))

theorem pairMap_apply (z : Fin 2 × Fin 4 → K) (μ : Fin r → K) :
    pairMap alg z μ =
      ((Bsp alg).mkQ (μ * aLin alg (pt z 0)), (Bsp alg).mkQ (μ * aLin alg (pt z 1))) := rfl

/-- `ker T z = 𝔐(⟨x₀, x₁⟩)`. -/
theorem ker_pairMap (z : Fin 2 × Fin 4 → K) :
    LinearMap.ker (pairMap alg z) = transp alg (Submodule.span K {pt z 0, pt z 1}) := by
  ext μ
  rw [LinearMap.mem_ker, pairMap_apply, mem_transp_span]
  simp only [Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Submodule.mkQ_apply]

theorem pairMap_add (z z' : Fin 2 × Fin 4 → K) (μ : Fin r → K) :
    pairMap alg (z + z') μ = pairMap alg z μ + pairMap alg z' μ := by
  have e : ∀ k, pt (z + z') k = pt z k + pt z' k := fun k => rfl
  simp only [pairMap_apply, e, map_add, mul_add, Prod.mk_add_mk]

theorem pairMap_smul (c : K) (z : Fin 2 × Fin 4 → K) (μ : Fin r → K) :
    pairMap alg (c • z) μ = c • pairMap alg z μ := by
  have e : ∀ k, pt (c • z) k = c • pt z k := fun k => rfl
  simp only [pairMap_apply, e, map_smul, mul_smul_comm, Prod.smul_mk]

/-- The entries of `T z` are polynomial (even linear) in `z`. -/
theorem isPolyFun_pairMap (μ : Fin r → K)
    (f : Module.Dual K (((Fin r → K) ⧸ Bsp alg) × ((Fin r → K) ⧸ Bsp alg))) :
    IsPolyFun (fun z => f (pairMap alg z μ)) := by
  classical
  refine IsPolyFun.of_linear _ (fun z z' => ?_) (fun c z => ?_)
  · rw [pairMap_add, map_add]
  · rw [pairMap_smul, map_smul, smul_eq_mul]

variable (h1 : SN1 alg) (h2 : SN2 alg)

include h1 h2

/-- **R3, Bestandsaufnahme §3 Schritt 2**: at length 31 with (SN1), (SN2) and `s = 0` there is
a polynomial function `G` on `K^{2×4}`, not vanishing everywhere, such that every pair
`z = (x₀, x₁)` with `G z ≠ 0` is good: `a(x₀)` has no zero coordinate, `x₀, x₁` are
independent, and `dim 𝔐(⟨x₀, x₁⟩) = 2`.

`G` is the product of the `31` coordinates of `a(x₀)` with the semicontinuity polynomial of
`T z` at the witness `(e₀, w₁)`, where `w₁` is a direction of maximal star rank `3`
(`exists_maxRank_completion`). -/
theorem exists_poly_good (hr : r = 31) (hs : finrank K (commonKer alg) = 0) :
    ∃ G : (Fin 2 × Fin 4 → K) → K, IsNonzeroPolyFun G ∧ ∀ z, G z ≠ 0 →
      (∀ t, aform alg t (pt z 0) ≠ 0) ∧ LinearIndependent K ![pt z 0, pt z 1] ∧
        finrank K (transp alg (Submodule.span K {pt z 0, pt z 1})) = 2 := by
  subst hr
  classical
  obtain ⟨w, hw, hmax⟩ := exists_maxRank_completion alg
  have hρ := isGreatest_starRank_of_max alg hmax
  obtain ⟨e3, -⟩ := satzA425_profile alg h1 h2 hw hmax hs
  rw [finrank_range_fX_eq] at e3
  set z₀ := ofPair (Pi.single 0 1) (w 0) with hz₀
  have hdim₀ : finrank K (transp alg (Submodule.span K {pt z₀ 0, pt z₀ 1})) = 2 := by
    have := finrank_transp_pair alg h1 (w 0)
    rw [pt_ofPair_zero, pt_ofPair_one]
    omega
  obtain ⟨G₀, hG₀, hG₀z, hG₀le⟩ :=
    exists_poly_finrank_ker_le (pairMap alg) (isPolyFun_pairMap alg) z₀
  rw [ker_pairMap, hdim₀] at hG₀le
  let Ga : (Fin 2 × Fin 4 → K) → K := fun z => ∏ t, aform alg t (pt z 0)
  have hGa : IsPolyFun Ga := by
    obtain ⟨P, hP⟩ : IsPolyFun (fun z : Fin 2 × Fin 4 → K => ∏ t ∈ Finset.univ,
        aform alg t (pt z 0)) := by
      have : ∀ s : Finset (Fin 31), IsPolyFun (fun z : Fin 2 × Fin 4 → K =>
          ∏ t ∈ s, aform alg t (pt z 0)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using IsPolyFun.const (σ := Fin 2 × Fin 4) (1 : K)
        | @insert a s ha ih =>
          simp only [Finset.prod_insert ha]
          refine IsPolyFun.mul ?_ ih
          refine IsPolyFun.of_linear _ (fun z z' => ?_) (fun c z => ?_)
          · exact map_add (aform alg a) (pt z 0) (pt z' 0)
          · exact map_smul (aform alg a) c (pt z 0)
      exact this _
    exact ⟨P, hP⟩
  refine ⟨fun z => G₀ z * Ga z, ⟨hG₀.mul hGa, z₀, ?_⟩, ?_⟩
  · refine mul_ne_zero hG₀z ?_
    rw [Finset.prod_ne_zero_iff]
    intro t _
    rw [pt_ofPair_zero]
    exact (sn1_iff alg).mp h1 t
  · intro z hz
    have hz₁ : G₀ z ≠ 0 := left_ne_zero_of_mul hz
    have hz₂ : Ga z ≠ 0 := right_ne_zero_of_mul hz
    have ha : ∀ t, aform alg t (pt z 0) ≠ 0 := fun t ht =>
      hz₂ (Finset.prod_eq_zero (Finset.mem_univ t) ht)
    have hle := hG₀le z hz₁
    rw [ker_pairMap] at hle
    have hind : LinearIndependent K ![pt z 0, pt z 1] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      by_contra hne
      have hb : b ≠ 0 := by
        intro hb
        rw [hb, zero_smul, add_zero] at hab
        have ha0 : a ≠ 0 := fun h => hne ⟨h, hb⟩
        have hx : pt z 0 = 0 := (smul_eq_zero.mp hab).resolve_left ha0
        exact ha 0 (by rw [hx, map_zero])
      -- `x₁ ∈ K x₀`, so `𝔐(⟨x₀, x₁⟩) ⊇ 𝔐(K x₀)` has dimension `5`
      have hx₁ : pt z 1 ∈ K ∙ pt z 0 := by
        rw [Submodule.mem_span_singleton]
        refine ⟨-(b⁻¹ * a), ?_⟩
        have : b • pt z 1 = -(a • pt z 0) := eq_neg_of_add_eq_zero_right hab
        calc -(b⁻¹ * a) • pt z 0 = b⁻¹ • -(a • pt z 0) := by rw [smul_neg, smul_smul, neg_smul]
          _ = pt z 1 := by rw [← this, smul_smul, inv_mul_cancel₀ hb, one_smul]
      have hsp : Submodule.span K {pt z 0, pt z 1} ≤ K ∙ pt z 0 := by
        rw [Submodule.span_le]
        rintro v (rfl | rfl)
        · exact Submodule.mem_span_singleton_self _
        · exact hx₁
      have h5 := finrank_transp_line alg (pt z 0) ha
      have hmono := Submodule.finrank_mono (transp_anti alg hsp)
      omega
    refine ⟨ha, hind, le_antisymm hle ?_⟩
    exact (a1_open alg h1 h2 hs (pt z 0) (pt z 1) ha hind).1

/-- **Good pairs carry the A1 structure**: with `G` from `exists_poly_good`, every `z` with
`G z ≠ 0` spans a plane `P₂` with `dim 𝔐(P₂) = 2` whose product span modulo `𝓑` is a
line. -/
theorem a1_of_poly (hr : r = 31) (hs : finrank K (commonKer alg) = 0) :
    ∃ G : (Fin 2 × Fin 4 → K) → K, IsNonzeroPolyFun G ∧ ∀ z, G z ≠ 0 →
      (∀ t, aform alg t (pt z 0) ≠ 0) ∧ LinearIndependent K ![pt z 0, pt z 1] ∧
        finrank K (transp alg (Submodule.span K {pt z 0, pt z 1})) = 2 ∧
        finrank K ((prodSpan alg (Submodule.span K {pt z 0, pt z 1})).map (Bsp alg).mkQ) = 1 := by
  obtain ⟨G, hG, hgood⟩ := exists_poly_good alg h1 h2 hr hs
  refine ⟨G, hG, fun z hz => ?_⟩
  obtain ⟨ha, hind, h2d⟩ := hgood z hz
  subst hr
  exact ⟨ha, hind, h2d, (a1_open alg h1 h2 hs (pt z 0) (pt z 1) ha hind).2 h2d⟩

end R3

end T425
end YangBounds

#print axioms YangBounds.T425.finrank_map_eq_of_ker
#print axioms YangBounds.T425.sCore_std_eq
#print axioms YangBounds.T425.a1_base
#print axioms YangBounds.T425.a1_open
#print axioms YangBounds.T425.exists_poly_finrank_ker_le
#print axioms YangBounds.T425.ker_pairMap
#print axioms YangBounds.T425.isPolyFun_pairMap
#print axioms YangBounds.T425.exists_poly_good
#print axioms YangBounds.T425.a1_of_poly
