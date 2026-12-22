module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.T425Generic
public import YangBounds.Z425Alg
public import Mathlib.Algebra.MvPolynomial.Monad

@[expose] public section

/-!
# `⟨4,2,5⟩`: Satz A

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: Satz A for `⟨4,2,5⟩` and the bound with Satz C as the only hypothesis, used by
`C425End.lean`. Needed for the end theorems `yang_plus_one_all`, `plus_one_bundle`,
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425/A425.lean` (stage E4 there). Declarations that no end theorem
needs were removed in the clean-up round; sources, plans, tasks and stage names below refer to that
origin.

Sources: `erkundung/chatgpt-425-geschlossene-beweisfassung.md` §7.1 (Satz A: A1–A4) and §6.2
(Satz Z); `erkundung/n2n/opus-bestandsaufnahme-lean-425.md` §§2, 3.

## The argument

Let `alg` be a normal form of `⟨4,2,5⟩` of length 31 with (SN1), (SN2) over an infinite field,
with `s = dim D = dim 𝔐(X) = 0`. Write `𝓑 = b(Y)` and `𝔐(V) = {μ : μ ⊙ a(V) ⊆ 𝓑}`.

1. **Three good planes** (`exists_three_planes`). By R3 (`a1_of_poly`, stage E3) there are
   `p₀, p₁, p₂, p₃ ∈ X`, linearly independent, such that each of the planes
   `P₁ = ⟨p₀, p₁⟩`, `P₂ = ⟨p₂, p₃⟩`, `P₃ = ⟨p₀, p₂⟩` carries the A1 structure:
   `dim 𝔐(Pᵢ) = 2`, and the products `μ ⊙ a(x)` (`μ ∈ 𝔐(Pᵢ)`, `x ∈ X`) span a line modulo `𝓑`.
2. **Linking** (`exists_link`). If `P` carries the A1 structure and `P' ⊆ P + K x`, the map
   `μ ↦ [μ ⊙ a(x)]` from the plane `𝔐(P)` to that line has a kernel vector `m ≠ 0`; then
   `m ∈ 𝔐(P + K x) ⊆ 𝔐(P')`. As `𝔐(X) = 0`, some `m ⊙ a(y) ∉ 𝓑`, and this vector lies in both
   product spans. Applied to `(P₁, P₃)` and `(P₂, P₃)`: all three product lines modulo `𝓑` are
   the same line `⟨[ϑ]⟩`.
3. **Satz Z** (`satzA425_core`). `𝔐̂ = 𝔐(P₁) + 𝔐(P₂)` satisfies `𝔐̂ ⊙ a(X) ⊆ 𝓑 + Kϑ`, and
   `𝔐(P₁) ∩ 𝔐(P₂) = 𝔐(P₁ + P₂) = 𝔐(X) = 0`, so `dim 𝔐̂ = 4`. Satz Z (stage E5,
   `SatzZ425.satzZ425_alg`) gives `dim 𝔐̂ ≤ 3`. Contradiction.

This replaces A2–A4 of the prose (rational map `[ξ] ↦ 𝔐(ker ξ)`, linearity lemma, trace lemma).
The space `𝔐̂` is the image `M(X*)` of the prose's linear map `M`, built from two of its
restrictions to generic lines; the constancy of `[ϑ]`, which the prose gets from the trace
lemma, comes from the linking step. See `bericht-e4.md`.

## Main results

* `satzA425_core`: no normal form of length 31 with (SN1), (SN2), `dim D = 0` over an infinite
  field. Neither `ρ`, `l`, `h` nor (QuadPolar) are used.
* `satzA425NF`, `satzA425`: the hypotheses `SatzA425NF` and `SatzA425` of `E425End.lean`.
* `n425_rank_ge_of_C`: the final statement `32 ≤ R_K(⟨4,2,5⟩)` with
  Satz C for 5-6b as the only remaining hypothesis.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace A425

open Module YangN4Haupt Rect N4 N425 T425
open YangN3Teil2 (IsPolyFun IsNonzeroPolyFun)

universe u

/-! ## A line modulo a subspace -/

section Line

variable {K : Type u} [Field K] {r : ℕ}

/-- If `Q` is a line modulo `B` and `v ∈ Q \ B`, then `Q ⊆ B + K v`. -/
theorem le_sup_span_of_line {B Q : Submodule K (Fin r → K)}
    (hQ : finrank K (Q.map B.mkQ) = 1) {v : Fin r → K} (hvQ : v ∈ Q) (hvB : v ∉ B) :
    Q ≤ B ⊔ K ∙ v := by
  intro w hw
  have hv0 : B.mkQ v ≠ 0 := by
    intro h
    apply hvB
    have h' := LinearMap.mem_ker.mpr h
    rwa [Submodule.ker_mkQ] at h'
  have hspan : K ∙ B.mkQ v = Q.map B.mkQ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_map_of_mem hvQ
    · rw [finrank_span_singleton hv0, hQ]
  have hw' : B.mkQ w ∈ K ∙ B.mkQ v := hspan ▸ Submodule.mem_map_of_mem hw
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw'
  have h0 : B.mkQ (w - c • v) = 0 := by
    rw [map_sub, map_smul, hc, sub_self]
  have hB : w - c • v ∈ B := by
    have h' := LinearMap.mem_ker.mpr h0
    rwa [Submodule.ker_mkQ] at h'
  have hw_eq : w = (w - c • v) + c • v := by abel
  rw [hw_eq]
  exact Submodule.add_mem_sup hB (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v))

end Line

/-! ## Linking two planes with the A1 structure -/

section Link

variable {K : Type u} [Field K] {r : ℕ} (alg : BilinearAlgorithm K 4 2 5 r)

/-- `μ ⊙ a(x)` with `μ ∈ 𝔐(V)` lies in the product span of `V`. -/
theorem mul_mem_prodSpan {V : Submodule K (Fin 4 → K)} {μ : Fin r → K}
    (hμ : μ ∈ transp alg V) (x : Fin 4 → K) : μ * aLin alg x ∈ prodSpan alg V :=
  Submodule.subset_span ⟨μ, hμ, x, rfl⟩

/-- **Linking** (step 2): let `P` carry the A1 structure (`dim 𝔐(P) = 2`, product span a line
modulo `𝓑`), let `𝔐(X) = 0` and `P' ⊆ P + K x`. Then the product spans of `P` and `P'` share a
vector outside `𝓑`. -/
theorem exists_link (htop : transp alg ⊤ = ⊥) {P P' : Submodule K (Fin 4 → K)}
    (x : Fin 4 → K) (hP : finrank K (transp alg P) = 2)
    (hPl : finrank K ((prodSpan alg P).map (Bsp alg).mkQ) = 1) (hle : P' ≤ P ⊔ K ∙ x) :
    ∃ v, v ∉ Bsp alg ∧ v ∈ prodSpan alg P ∧ v ∈ prodSpan alg P' := by
  let f : transp alg P →ₗ[K] (Fin r → K) ⧸ Bsp alg :=
    (Bsp alg).mkQ ∘ₗ (LinearMap.mul K (Fin r → K)).flip (aLin alg x) ∘ₗ (transp alg P).subtype
  have hrange : LinearMap.range f ≤ (prodSpan alg P).map (Bsp alg).mkQ := by
    rintro _ ⟨μ, rfl⟩
    exact Submodule.mem_map_of_mem (mul_mem_prodSpan alg μ.2 x)
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hr1 : finrank K (LinearMap.range f) ≤ 1 := hPl ▸ Submodule.finrank_mono hrange
  have hker : LinearMap.ker f ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hrk
    omega
  obtain ⟨⟨m, hmP⟩, hmker, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hm0' : m ≠ 0 := fun h => hm0 (by subst h; rfl)
  have hmx : m * aLin alg x ∈ Bsp alg := by
    have h0 : (Bsp alg).mkQ (m * aLin alg x) = 0 := LinearMap.mem_ker.mp hmker
    have h' : m * aLin alg x ∈ LinearMap.ker (Bsp alg).mkQ := h0
    rwa [Submodule.ker_mkQ] at h'
  have hmP' : m ∈ transp alg P' := by
    refine transp_anti alg hle ?_
    rw [transp_sup]
    refine ⟨hmP, ?_⟩
    show m ∈ transp alg (Submodule.span K {x})
    rw [mem_transp_span]
    rintro y rfl
    exact hmx
  have hnot : ¬ ∀ y, m * aLin alg y ∈ Bsp alg := by
    intro hall
    have hmtop : m ∈ transp alg ⊤ := fun y _ => hall y
    rw [htop, Submodule.mem_bot] at hmtop
    exact hm0' hmtop
  obtain ⟨y, hy⟩ := not_forall.mp hnot
  exact ⟨m * aLin alg y, hy, mul_mem_prodSpan alg hmP y, mul_mem_prodSpan alg hmP' y⟩

end Link

/-! ## Three good planes -/

section Planes

variable {K : Type u} [Field K]

/-- The pair `(u_a, u_b)` of rows of `u ∈ K^{4×4}`, as a point of `K^{2×4}`. -/
def rowPair (u : Fin 4 × Fin 4 → K) (a b : Fin 4) : Fin 2 × Fin 4 → K :=
  fun p => u (![a, b] p.1, p.2)

/-- Composition of a polynomial function with polynomial coordinates. -/
theorem isPolyFun_comp {σ τ : Type*} {G : (σ → K) → K} (hG : IsPolyFun G)
    (φ : (τ → K) → σ → K) (hφ : ∀ s, IsPolyFun (fun u => φ u s)) :
    IsPolyFun (fun u => G (φ u)) := by
  obtain ⟨P, hP⟩ := hG
  choose Q hQ using hφ
  refine ⟨MvPolynomial.bind₁ Q P, fun u => ?_⟩
  have e := MvPolynomial.eval₂Hom_bind₁ (RingHom.id K) u Q P
  change MvPolynomial.eval u (MvPolynomial.bind₁ Q P) =
    MvPolynomial.eval (fun s => MvPolynomial.eval u (Q s)) P at e
  rw [e, hP]
  congr 1
  funext s
  exact hQ s u

/-- A polynomial function on pairs stays a nonzero polynomial function in the rows `a ≠ b`. -/
theorem isNonzeroPolyFun_rowPair {G : (Fin 2 × Fin 4 → K) → K} (hG : IsNonzeroPolyFun G)
    {a b : Fin 4} (hab : a ≠ b) : IsNonzeroPolyFun (fun u => G (rowPair u a b)) := by
  classical
  obtain ⟨hGp, z₀, hz₀⟩ := hG
  refine ⟨isPolyFun_comp hGp _ fun s => IsPolyFun.coord _, ?_⟩
  refine ⟨fun p => if p.1 = a then z₀ (0, p.2) else z₀ (1, p.2), ?_⟩
  convert hz₀ using 2
  funext ⟨k, i⟩
  fin_cases k
  · simp [rowPair]
  · simp [rowPair, hab.symm]

/-- The determinant of `u ∈ K^{4×4}` is a nonzero polynomial function. -/
theorem isNonzeroPolyFun_det :
    IsNonzeroPolyFun (fun u : Fin 4 × Fin 4 → K => (Matrix.of fun i j => u (i, j)).det) := by
  classical
  refine ⟨IsPolyFun.det (fun i j u => u (i, j)) fun i j => IsPolyFun.coord _, ?_⟩
  refine ⟨fun p => if p.1 = p.2 then 1 else 0, ?_⟩
  have : (Matrix.of fun i j => (fun p : Fin 4 × Fin 4 => if p.1 = p.2 then (1 : K) else 0)
      (i, j)) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  show (Matrix.of fun i j => (fun p : Fin 4 × Fin 4 => if p.1 = p.2 then (1 : K) else 0)
    (i, j)).det ≠ 0
  rw [this, Matrix.det_one]
  exact one_ne_zero

variable {r : ℕ} (alg : BilinearAlgorithm K 4 2 5 r)

/-- A plane `⟨x₀, x₁⟩` carries the A1 structure. -/
def A1Plane (x₀ x₁ : Fin 4 → K) : Prop :=
  finrank K (transp alg (Submodule.span K {x₀, x₁})) = 2 ∧
    finrank K ((prodSpan alg (Submodule.span K {x₀, x₁})).map (Bsp alg).mkQ) = 1

/-- **Step 1: three good planes.** At length 31 with (SN1), (SN2), `s = 0` over an infinite
field there are linearly independent `p₀, …, p₃` such that `⟨p₀, p₁⟩`, `⟨p₂, p₃⟩` and
`⟨p₀, p₂⟩` carry the A1 structure. -/
theorem exists_three_planes [Infinite K] (h1 : SN1 alg) (h2 : SN2 alg) (hr : r = 31)
    (hs : finrank K (commonKer alg) = 0) :
    ∃ p : Fin 4 → Fin 4 → K, LinearIndependent K p ∧ A1Plane alg (p 0) (p 1) ∧
      A1Plane alg (p 2) (p 3) ∧ A1Plane alg (p 0) (p 2) := by
  classical
  obtain ⟨G, hG, hgood⟩ := a1_of_poly alg h1 h2 hr hs
  have hall : IsNonzeroPolyFun (fun u : Fin 4 × Fin 4 → K =>
      ((G (rowPair u 0 1) * G (rowPair u 2 3)) * G (rowPair u 0 2)) *
        (Matrix.of fun i j => u (i, j)).det) :=
    (((isNonzeroPolyFun_rowPair hG (by decide)).mul (isNonzeroPolyFun_rowPair hG (by decide))).mul
      (isNonzeroPolyFun_rowPair hG (by decide))).mul isNonzeroPolyFun_det
  obtain ⟨-, u, hu⟩ := hall
  have hd : (Matrix.of fun i j => u (i, j)).det ≠ 0 := right_ne_zero_of_mul hu
  have hu₁ := left_ne_zero_of_mul hu
  have h02 : G (rowPair u 0 2) ≠ 0 := right_ne_zero_of_mul hu₁
  have hu₂ := left_ne_zero_of_mul hu₁
  have h23 : G (rowPair u 2 3) ≠ 0 := right_ne_zero_of_mul hu₂
  have h01 : G (rowPair u 0 1) ≠ 0 := left_ne_zero_of_mul hu₂
  refine ⟨fun i j => u (i, j), ?_, ?_, ?_, ?_⟩
  · exact Matrix.linearIndependent_rows_of_det_ne_zero hd
  · obtain ⟨-, -, a, b⟩ := hgood _ h01
    exact ⟨a, b⟩
  · obtain ⟨-, -, a, b⟩ := hgood _ h23
    exact ⟨a, b⟩
  · obtain ⟨-, -, a, b⟩ := hgood _ h02
    exact ⟨a, b⟩

end Planes

/-! ## Satz A -/

section SatzA

variable {K : Type u} [Field K]

/-- **Satz A** (prose §7.1, profiles 5-4b and 5-6b with `D = 0`): a normal form of `⟨4,2,5⟩`
of length 31 with (SN1), (SN2) and `dim D = 0` over an infinite field does not exist. -/
theorem satzA425_core [Infinite K] (alg : BilinearAlgorithm K 4 2 5 31) (h1 : SN1 alg)
    (h2 : SN2 alg) (hs : finrank K (commonKer alg) = 0) : False := by
  classical
  have htop : transp alg ⊤ = ⊥ := by
    rw [← Submodule.finrank_eq_zero, ← finrank_commonKer_eq alg h1]
    exact hs
  obtain ⟨p, hind, ⟨hP1, hP1l⟩, ⟨hP2, hP2l⟩, ⟨hP3, hP3l⟩⟩ :=
    exists_three_planes alg h1 h2 rfl hs
  set P1 := Submodule.span K {p 0, p 1} with hP1def
  set P2 := Submodule.span K {p 2, p 3} with hP2def
  set P3 := Submodule.span K {p 0, p 2} with hP3def
  -- step 2: the three product lines agree
  have hle13 : P3 ≤ P1 ⊔ K ∙ p 2 := by
    rw [hP3def, Submodule.span_le]
    rintro v (rfl | rfl)
    · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hle23 : P3 ≤ P2 ⊔ K ∙ p 0 := by
    rw [hP3def, Submodule.span_le]
    rintro v (rfl | rfl)
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
  obtain ⟨v, hvB, hv1, hv3⟩ := exists_link alg htop (p 2) hP1 hP1l hle13
  obtain ⟨v', hv'B, hv'2, hv'3⟩ := exists_link alg htop (p 0) hP2 hP2l hle23
  have hL1 := le_sup_span_of_line hP1l hv1 hvB
  have hL3 := le_sup_span_of_line hP3l hv3 hvB
  have hL2 := le_sup_span_of_line hP2l hv'2 hv'B
  have hL2' : prodSpan alg P2 ≤ Bsp alg ⊔ K ∙ v :=
    hL2.trans (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr (hL3 hv'3)))
  -- step 3: `𝔐(P₁) + 𝔐(P₂)` has dimension 4 and products in `𝓑 + K v`
  have hsup : P1 ⊔ P2 = ⊤ := by
    have hspan : Submodule.span K (Set.range p) = ⊤ :=
      hind.span_eq_top_of_card_eq_finrank (by simp)
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
    · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
    · exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
    · exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have hinf : transp alg P1 ⊓ transp alg P2 = ⊥ := by
    rw [← transp_sup, hsup, htop]
  have hdim : finrank K ↥(transp alg P1 ⊔ transp alg P2) = 4 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (transp alg P1) (transp alg P2)
    rw [hinf, finrank_bot, hP1, hP2] at this
    omega
  have hZ := SatzZ425.satzZ425_alg alg h1 h2 (transp alg P1 ⊔ transp alg P2) v
    (fun μ hμ x => by
      obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Submodule.mem_sup.mp hμ
      change (μ₁ + μ₂) * aLin alg x ∈ Bsp alg ⊔ K ∙ v
      rw [add_mul]
      exact add_mem (hL1 (mul_mem_prodSpan alg hμ₁ x)) (hL2' (mul_mem_prodSpan alg hμ₂ x)))
  omega

/-- `SatzA425At` at every normal form of length 31 with (SN1), (SN2) over an infinite field. -/
theorem satzA425At_of_sn [Infinite K] (alg : BilinearAlgorithm K 4 2 5 31) (h1 : SN1 alg)
    (h2 : SN2 alg) : SatzA425At alg :=
  fun hs _ _ => satzA425_core alg h1 h2 hs

end SatzA

/-- **The hypothesis `SatzA425NF`** of `E425End.lean`. -/
theorem satzA425NF : SatzA425NF.{u} := fun _ _ _ alg h1 h2 _ => satzA425At_of_sn alg h1 h2

/-- **The hypothesis `SatzA425`** of `E425End.lean` (generic form). -/
theorem satzA425 : SatzA425.{u} := satzA425_of_NF satzA425NF

/-! ## The final statement with Satz C for 5-6b as the only hypothesis -/

section Final

/-- **Final statement relative to Satz C for 5-6b**: `32 ≤ R_K(⟨4,2,5⟩)`. -/
theorem n425_rank_ge_of_C (hC : SatzC425.{u}) (K : Type u) [Field K] :
    32 ≤ tensorRank K 4 2 5 :=
  n425_rank_ge satzA425 hC K

end Final

end A425
end YangBounds

#print axioms YangBounds.A425.le_sup_span_of_line
#print axioms YangBounds.A425.exists_link
#print axioms YangBounds.A425.isPolyFun_comp
#print axioms YangBounds.A425.isNonzeroPolyFun_rowPair
#print axioms YangBounds.A425.isNonzeroPolyFun_det
#print axioms YangBounds.A425.exists_three_planes
#print axioms YangBounds.A425.satzA425_core
#print axioms YangBounds.A425.satzA425At_of_sn
#print axioms YangBounds.A425.satzA425NF
#print axioms YangBounds.A425.satzA425
#print axioms YangBounds.A425.n425_rank_ge_of_C
