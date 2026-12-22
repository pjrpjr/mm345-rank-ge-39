module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.Bilinear425
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Satz Z: trace lemma, zero divisors, Satz Z over any field

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: Satz Z over any field, used by `Z425Alg.lean`. Needed for the end theorems
`yang_plus_one_all`, `plus_one_bundle`, `rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425/Z425.lean`. Declarations that no end theorem needs were
removed in the clean-up round; sources, plans, tasks and stage names below refer to that origin.

Source: `erkundung/chatgpt-425-geschlossene-beweisfassung.md`, §6.1 (trace lemma, bilinear
bound) and §6.2 (Satz Z, steps Z0 to Z6); `erkundung/n2n/opus-bestandsaufnahme-lean-425.md`,
§§1.5, 2.1 (field convention: everything over `F`, only the bilinear bound over `F̄`).

## Setting

`k` is a field, `X`, `Y` finite-dimensional, `a : X → k^r` and `b : Y → k^r` linear. The
coordinatewise product `⊙` is the product `*` of `Fin r → k`. `B = b(Y)` is `LinearMap.range b`.

* `SN a b`: `a(x) ⊙ b(y) = 0 → x = 0 ∨ y = 0` (prose (SN));
* `AllNonzero a`: every coordinate form `A_t = (x ↦ a(x)_t)` is nonzero.

## Main results

* `zd_structure` (Z1–Z2), `zd_unique` (Z4): the structure of a zero divisor and the uniqueness of
  its multiplier line.
* `satzZ_closed`, `satzZ_closed_B`: Satz Z over an algebraically closed field, for abstract
  `X`, `Y` (Z0 and Z1–Z6).
* `exists_ne_zero_mulVec_of_map`: a linear system over `F` with a nonzero solution over an
  extension field has a nonzero solution over `F` (the descent used below).
* `satzZ`: Satz Z over every field `F`, for `X = F^n`, `Y = F^m`; the proof extends
  scalars to `AlgebraicClosure F` and uses `satzZ_closed`.
* `satzZ425`: the case `(n, m) = (4, 5)`, used by `Z425Alg.lean`.

The trace lemma and the forms `satzZ_B`, `satzZ_trace` (A4) and their `⟨4,2,5⟩` cases of the
origin were removed in the clean-up round.
-/

namespace SatzZ425

open Module Matrix

noncomputable section

/-! ## The bilinear bound with values in a subspace -/

section Bound

variable {k : Type*} [Field k]

/-- The bilinear bound of `Bilinear425` for a bilinear map with values in a subspace `S`. -/
theorem exists_zero_of_mem [IsAlgClosed k] {V W Z : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
    (S : Submodule k Z) (hV : 0 < finrank k V) (hW : 0 < finrank k W)
    (hN : finrank k S + 2 ≤ finrank k V + finrank k W)
    (β : V →ₗ[k] W →ₗ[k] Z) (hβ : ∀ v w, β v w ∈ S) :
    ∃ v : V, v ≠ 0 ∧ ∃ w : W, w ≠ 0 ∧ β v w = 0 := by
  let β' : V →ₗ[k] W →ₗ[k] S :=
    LinearMap.mk₂ k (fun v w => ⟨β v w, hβ v w⟩)
      (fun v v' w => by ext; simp) (fun c v w => by ext; simp)
      (fun v w w' => by ext; simp) (fun c v w => by ext; simp)
  obtain ⟨v, hv, w, hw, h⟩ := Bilinear425.exists_ne_zero_bilin_eq_zero k hV hW hN β'
  refine ⟨v, hv, w, hw, ?_⟩
  have := congrArg Subtype.val h
  simpa [β'] using this

end Bound

/-! ## The trace lemma (Spurlemma, prose §6.1) -/

section Trace

variable {k : Type*} [Field k] {U : Type*} [AddCommGroup U] [Module k U]

end Trace

/-! ## Zero divisors (prose §6.2, Z1–Z6) -/

section Zero

variable {k : Type*} [Field k] {X Y : Type*} [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] {r : ℕ}

/-- (SN): `a(x) ⊙ b(y) = 0` only for `x = 0` or `y = 0`. -/
def SN (a : X →ₗ[k] (Fin r → k)) (b : Y →ₗ[k] (Fin r → k)) : Prop :=
  ∀ x y, a x * b y = 0 → x = 0 ∨ y = 0

/-- Every coordinate form `A_t` is nonzero. -/
def AllNonzero (a : X →ₗ[k] (Fin r → k)) : Prop := ∀ t, ∃ x, a x t ≠ 0

variable {a : X →ₗ[k] (Fin r → k)} {b : Y →ₗ[k] (Fin r → k)}

theorem b_injective (hSN : SN a b) {x₀ : X} (hx₀ : x₀ ≠ 0) : Function.Injective b := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  rcases hSN x₀ y (by rw [hy, mul_zero]) with h | h
  · exact absurd h hx₀
  · exact h

/-- **Core of Z2.** If `μ ⊙ a(x₀) = 0` with `x₀ ≠ 0`, then `μ ⊙ a(x) ∈ B` forces
`μ ⊙ a(x) = 0`. -/
theorem mul_eq_zero_of_mem_range (hSN : SN a b) {μ : Fin r → k} {x₀ : X} (hx₀ : x₀ ≠ 0)
    (h0 : μ * a x₀ = 0) {x : X} (hx : μ * a x ∈ LinearMap.range b) : μ * a x = 0 := by
  obtain ⟨y, hy⟩ := hx
  have hp : a x₀ * b y = 0 := by
    rw [hy]
    calc a x₀ * (μ * a x) = a x * (μ * a x₀) := by ring
      _ = 0 := by rw [h0, mul_zero]
  rcases hSN x₀ y hp with h | h
  · exact absurd h hx₀
  · rw [← hy, h, map_zero]

/-- `μ ≠ 0` and all `A_t ≠ 0` give some `x` with `μ ⊙ a(x) ≠ 0`. -/
theorem exists_mul_ne_zero (hA : AllNonzero a) {μ : Fin r → k} (hμ : μ ≠ 0) :
    ∃ x, μ * a x ≠ 0 := by
  obtain ⟨t, ht⟩ : ∃ t, μ t ≠ 0 := by
    by_contra h
    push Not at h
    exact hμ (funext h)
  obtain ⟨x, hx⟩ := hA t
  exact ⟨x, fun h => mul_ne_zero ht hx (congrFun h t)⟩

/-- With `f(B) = 0` and `f(ϑ) = 1`, every `s ∈ B + kϑ` has `s − f(s) ϑ ∈ B`. -/
theorem sub_smul_mem {Z : Type*} [AddCommGroup Z] [Module k Z] {B : Submodule k Z} {ϑ : Z}
    {f : Dual k Z} (hf : ∀ v ∈ B, f v = 0) (hfϑ : f ϑ = 1) {s : Z} (hs : s ∈ B ⊔ k ∙ ϑ) :
    s - f s • ϑ ∈ B := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have : f (u + c • ϑ) = c := by simp [hf u hu, hfϑ]
  rw [this, add_sub_cancel_right]
  exact hu

/-- A functional `f` with `f(B) = 0` and `f(ϑ) = 1` for `ϑ ∉ B`. -/
theorem exists_dual_one {Z : Type*} [AddCommGroup Z] [Module k Z] {B : Submodule k Z} {ϑ : Z}
    (hϑ : ϑ ∉ B) : ∃ f : Dual k Z, (∀ v ∈ B, f v = 0) ∧ f ϑ = 1 := by
  obtain ⟨f, hf, hfB⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hϑ inferInstance
  refine ⟨(f ϑ)⁻¹ • f, fun v hv => ?_, by simp [hf]⟩
  have : f v ∈ B.map f := Submodule.mem_map_of_mem hv
  rw [hfB, Submodule.mem_bot] at this
  simp [this]

/-- **Z1–Z2: structure of a zero divisor.** Let `μ ⊙ a(X) ⊆ B + kϑ` with `ϑ ∉ B` (through
`f`), `μ ≠ 0` and `μ ⊙ a(x₀) = 0` for some `x₀ ≠ 0`. Then there are a linear form `ξ` and
`w` with `ξ(w) = 1`, `ν = μ ⊙ a(w)`, `ν − ϑ ∈ B` and `μ ⊙ a(x) = ξ(x) ν` for all `x`. -/
theorem zd_structure (hSN : SN a b) {ϑ : Fin r → k} {f : Dual k (Fin r → k)}
    (hf : ∀ v ∈ LinearMap.range b, f v = 0) (hfϑ : f ϑ = 1) {μ : Fin r → k}
    (hμS : ∀ x, μ * a x ∈ LinearMap.range b ⊔ k ∙ ϑ) {x₁ : X} (hx₁ : μ * a x₁ ≠ 0)
    {x₀ : X} (hx₀ : x₀ ≠ 0) (h0 : μ * a x₀ = 0) :
    ∃ ξ : Dual k X, ∃ w : X, ξ w = 1 ∧ μ * a w - ϑ ∈ LinearMap.range b ∧
      ∀ x, μ * a x = ξ x • (μ * a w) := by
  let φ : X →ₗ[k] (Fin r → k) := LinearMap.mulLeft k μ ∘ₗ a
  have hφ : ∀ x, φ x = μ * a x := fun x => rfl
  let ξ : Dual k X := f ∘ₗ φ
  have hξ : ∀ x, ξ x = f (μ * a x) := fun x => rfl
  have hkey : ∀ x, μ * a x - ξ x • ϑ ∈ LinearMap.range b := fun x =>
    sub_smul_mem hf hfϑ (hμS x)
  have hvan : ∀ x, ξ x = 0 → μ * a x = 0 := by
    intro x hx
    apply mul_eq_zero_of_mem_range hSN hx₀ h0
    simpa [hx] using hkey x
  have hξ1 : ξ x₁ ≠ 0 := fun h => hx₁ (hvan x₁ h)
  set w := (ξ x₁)⁻¹ • x₁ with hw
  have hξw : ξ w = 1 := by
    rw [hw, map_smul, smul_eq_mul, inv_mul_cancel₀ hξ1]
  refine ⟨ξ, w, hξw, by simpa [hξw] using hkey w, fun x => ?_⟩
  have h := hvan (x - ξ x • w) (by rw [map_sub, map_smul, hξw, smul_eq_mul, mul_one, sub_self])
  rw [map_sub, map_smul, mul_sub, mul_smul_comm, sub_eq_zero] at h
  exact h

/-- Two linear forms on a space of dimension `≥ 3` have a common nonzero zero. -/
theorem exists_common_zero [FiniteDimensional k X] (hn : 3 ≤ finrank k X) (ξ ξ' : Dual k X) :
    ∃ x : X, x ≠ 0 ∧ ξ x = 0 ∧ ξ' x = 0 := by
  have h := LinearMap.finrank_range_add_finrank_ker (ξ.prod ξ')
  have h2 : finrank k (LinearMap.range (ξ.prod ξ')) ≤ 2 :=
    (Submodule.finrank_le _).trans (by simp)
  have hpos : 0 < finrank k (LinearMap.ker (ξ.prod ξ')) := by omega
  obtain ⟨⟨x, hx⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨x, fun h0 => hne (Subtype.ext h0), ?_, ?_⟩
  · have := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    simpa using this
  · have := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
    simpa using this

/-- **Z4: uniqueness of the multiplier line.** Two zero divisors `μ`, `μ'` with products in
`B + kϑ`, `ϑ ∉ B`, have `μ' ∈ kμ` (needs `dim X ≥ 3`). -/
theorem zd_unique [FiniteDimensional k X] (hSN : SN a b) (hA : AllNonzero a)
    (hn : 3 ≤ finrank k X) {ϑ : Fin r → k} {f : Dual k (Fin r → k)}
    (hf : ∀ v ∈ LinearMap.range b, f v = 0) (hfϑ : f ϑ = 1) {μ μ' : Fin r → k}
    (hμS : ∀ x, μ * a x ∈ LinearMap.range b ⊔ k ∙ ϑ)
    (hμ'S : ∀ x, μ' * a x ∈ LinearMap.range b ⊔ k ∙ ϑ) (hμ : μ ≠ 0) (hμ' : μ' ≠ 0)
    {x₀ x₀' : X} (hx₀ : x₀ ≠ 0) (hx₀' : x₀' ≠ 0) (h0 : μ * a x₀ = 0) (h0' : μ' * a x₀' = 0) :
    μ' ∈ k ∙ μ := by
  obtain ⟨x₁, hx₁⟩ := exists_mul_ne_zero hA hμ
  obtain ⟨x₁', hx₁'⟩ := exists_mul_ne_zero hA hμ'
  obtain ⟨ξ, w, hξw, hν, hlin⟩ := zd_structure hSN hf hfϑ hμS hx₁ hx₀ h0
  obtain ⟨ξ', w', -, hν', hlin'⟩ := zd_structure hSN hf hfϑ hμ'S hx₁' hx₀' h0'
  set ν := μ * a w
  set ν' := μ' * a w'
  -- `ν' − ν ∈ B`
  obtain ⟨y, hy⟩ : ν' - ν ∈ LinearMap.range b := by
    have := Submodule.sub_mem _ hν' hν
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨x, hx, hξx, hξ'x⟩ := exists_common_zero hn ξ ξ'
  have e1 : μ * a x = 0 := by rw [hlin x, hξx, zero_smul]
  have e2 : μ' * a x = 0 := by rw [hlin' x, hξ'x, zero_smul]
  have hp : a x * b y = 0 := by
    rw [hy]
    calc a x * (ν' - ν) = (μ' * a x) * a w' - (μ * a x) * a w := by
          simp only [ν, ν']
          ring
      _ = 0 := by rw [e1, e2]; simp
  have hνν : ν' = ν := by
    rcases hSN x y hp with h | h
    · exact absurd h hx
    · rw [h, map_zero] at hy
      exact sub_eq_zero.mp hy.symm
  rw [hνν] at hlin'
  refine Submodule.mem_span_singleton.mpr ⟨ξ' w, funext fun t => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hνt : ν t = 0
  · -- both multipliers vanish where `ν` does, since `A_t ≠ 0`
    have hz : ∀ (c : Fin r → k) (ζ : Dual k X), (∀ x, c * a x = ζ x • ν) → c t = 0 := by
      intro c ζ hc
      obtain ⟨z, hz⟩ := hA t
      have h' := congrFun (hc z) t
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hνt, mul_zero] at h'
      exact (mul_eq_zero.mp h').resolve_right hz
    rw [hz μ ξ hlin, hz μ' ξ' hlin', mul_zero]
  · have hawt : a w t ≠ 0 := by
      intro h
      apply hνt
      simp [ν, h]
    have h' := congrFun (hlin' w) t
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h'
    have hνt' : ν t = μ t * a w t := rfl
    rw [hνt'] at h'
    have := mul_right_cancel₀ hawt (h'.trans (by ring : ξ' w * (μ t * a w t) =
      ξ' w * μ t * a w t))
    rw [this]

end Zero

/-! ## Satz Z over an algebraically closed field (prose §6.2) -/

section Closed

variable {k : Type*} [Field k] {X Y : Type*} [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] {r : ℕ} {a : X →ₗ[k] (Fin r → k)} {b : Y →ₗ[k] (Fin r → k)}

/-- The multipliers `μ` with `μ ⊙ a(X) ⊆ S`, as a subspace of `k^r`. -/
def prodSub (a : X →ₗ[k] (Fin r → k)) (S : Submodule k (Fin r → k)) :
    Submodule k (Fin r → k) where
  carrier := {μ | ∀ x, μ * a x ∈ S}
  add_mem' := fun ha hb x => by rw [add_mul]; exact S.add_mem (ha x) (hb x)
  zero_mem' := fun x => by rw [zero_mul]; exact S.zero_mem
  smul_mem' := fun c μ hμ x => by rw [smul_mul_assoc]; exact S.smul_mem c (hμ x)

/-- The product map `(μ, x) ↦ μ ⊙ a(x)` on `M × X`. -/
def prodMap (a : X →ₗ[k] (Fin r → k)) (M : Submodule k (Fin r → k)) :
    M →ₗ[k] X →ₗ[k] (Fin r → k) :=
  (LinearMap.mul k (Fin r → k)).compl₁₂ M.subtype a

/-- **Z0** (prose §6.2, case `ϑ ∈ B`): if `μ ⊙ a(X) ⊆ B` for all `μ ∈ M`, then
`dim M + dim X ≤ dim Y + 1`. -/
theorem satzZ_closed_B [IsAlgClosed k] [FiniteDimensional k X] (hSN : SN a b) (hA : AllNonzero a)
    (hn : 1 ≤ finrank k X) (hnm : finrank k X ≤ finrank k Y + 1) (M : Submodule k (Fin r → k))
    (hM : ∀ μ ∈ M, ∀ x, μ * a x ∈ LinearMap.range b) :
    finrank k M + finrank k X ≤ finrank k Y + 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x₀, hx₀⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < finrank k X by omega)
  have hB : finrank k (LinearMap.range b) = finrank k Y :=
    LinearMap.finrank_range_of_inj (b_injective hSN hx₀)
  obtain ⟨μ, hμ, x, hx, h0⟩ := exists_zero_of_mem (LinearMap.range b) (by omega) (by omega)
    (by omega) (prodMap a M) (fun μ x => hM μ μ.2 x)
  have hμ' : (μ : Fin r → k) ≠ 0 := fun h => hμ (Subtype.ext h)
  obtain ⟨x', hx'⟩ := exists_mul_ne_zero hA hμ'
  exact hx' (mul_eq_zero_of_mem_range hSN hx h0 (hM μ μ.2 x'))

/-- **Z1–Z6** (prose §6.2, case `ϑ ∉ B`): `dim M + dim X ≤ dim Y + 2`. -/
theorem satzZ_closed_of_notMem [IsAlgClosed k] [FiniteDimensional k X] (hSN : SN a b) (hA : AllNonzero a)
    (hn : 3 ≤ finrank k X) (hnm : finrank k X ≤ finrank k Y + 1)
    (M : Submodule k (Fin r → k)) {ϑ : Fin r → k} (hϑ : ϑ ∉ LinearMap.range b)
    (hM : ∀ μ ∈ M, ∀ x, μ * a x ∈ LinearMap.range b ⊔ k ∙ ϑ) :
    finrank k M + finrank k X ≤ finrank k Y + 2 := by
  classical
  by_contra hlt
  push Not at hlt
  set B := LinearMap.range b with hBdef
  obtain ⟨x₀, hx₀⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < finrank k X by omega)
  have hB : finrank k B = finrank k Y := LinearMap.finrank_range_of_inj (b_injective hSN hx₀)
  obtain ⟨f, hf, hfϑ⟩ := exists_dual_one hϑ
  have hϑ0 : ϑ ≠ 0 := fun h => hϑ (h ▸ B.zero_mem)
  -- Z3: a zero divisor `(μ, xs)`
  have hS : finrank k ↥(B ⊔ k ∙ ϑ) ≤ finrank k Y + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq B (k ∙ ϑ)
    have h2 : finrank k (k ∙ ϑ) = 1 := finrank_span_singleton hϑ0
    omega
  obtain ⟨μs, hμs, xs, hxs, h0⟩ := exists_zero_of_mem (B ⊔ k ∙ ϑ) (by omega) (by omega)
    (by omega) (prodMap a M) (fun μ x => hM μ μ.2 x)
  set μ := (μs : Fin r → k) with hμdef
  have h0' : μ * a xs = 0 := h0
  have hμ : μ ≠ 0 := fun h => hμs (Subtype.ext h)
  have hμM : μ ∈ M := μs.2
  -- Z2: `μ ⊙ a(x) = ξ(x) ν` with `ν − ϑ ∈ B`
  obtain ⟨x₁, hx₁⟩ := exists_mul_ne_zero hA hμ
  obtain ⟨ξ, w, -, hν, hlin⟩ := zd_structure hSN hf hfϑ (hM μ hμM) hx₁ hxs h0'
  set ν := μ * a w with hνdef
  have hνB : ν ∉ B := by
    intro h
    apply hϑ
    have := B.sub_mem h hν
    rwa [sub_sub_cancel] at this
  have hν0 : ν ≠ 0 := fun h => hνB (h ▸ B.zero_mem)
  -- Z4, in the form used below
  have huniq : ∀ μ'' ∈ M, μ'' ≠ 0 → ∀ x, x ≠ 0 → μ'' * a x = 0 → μ'' ∈ k ∙ μ :=
    fun μ'' hM'' h0'' x hx hz =>
      zd_unique hSN hA hn hf hfϑ (hM μ hμM) (hM μ'' hM'') hμ h0'' hxs hx h0' hz
  -- a complement of `kμ` in `M`: `C = M ∩ {μ' : μ'_t = 0}` with `μ_t ≠ 0`
  obtain ⟨t, ht⟩ : ∃ t, μ t ≠ 0 := by
    by_contra h
    push Not at h
    exact hμ (funext h)
  set C := M ⊓ LinearMap.ker (LinearMap.proj t : (Fin r → k) →ₗ[k] k) with hCdef
  have hC : finrank k M ≤ finrank k C + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq M
      (LinearMap.ker (LinearMap.proj t : (Fin r → k) →ₗ[k] k))
    have h2 := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj t : (Fin r → k) →ₗ[k] k)
    have h3 : finrank k (LinearMap.range (LinearMap.proj t : (Fin r → k) →ₗ[k] k)) ≤ 1 :=
      (Submodule.finrank_le _).trans (by simp)
    have h4 : finrank k ↥(M ⊔ LinearMap.ker (LinearMap.proj t : (Fin r → k) →ₗ[k] k)) ≤ r :=
      (Submodule.finrank_le _).trans (by simp)
    rw [Module.finrank_fin_fun] at h2
    rw [← hCdef] at h1
    omega
  -- Z5–Z6: the map `C × X → k^r / kν`, with values in the image of `B`
  set L := k ∙ ν with hLdef
  let β : C →ₗ[k] X →ₗ[k] ((Fin r → k) ⧸ L) := (prodMap a C).compr₂ L.mkQ
  have hβ : ∀ μ' x, β μ' x ∈ B.map L.mkQ := by
    intro μ' x
    have hs := sub_smul_mem hf hfϑ (hM μ' μ'.2.1 x)
    set s := (μ' : Fin r → k) * a x
    refine ⟨s - f s • ϑ - f s • (ν - ϑ), B.sub_mem hs (B.smul_mem _ hν), ?_⟩
    change L.mkQ _ = L.mkQ s
    simp only [Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    have : s - f s • ϑ - f s • (ν - ϑ) - s = (-f s) • ν := by module
    rw [this]
    exact L.smul_mem _ (Submodule.mem_span_singleton_self ν)
  have hmapB : finrank k ↥(B.map L.mkQ) ≤ finrank k Y := hB ▸ Submodule.finrank_map_le _ _
  obtain ⟨μc, hμc, x, hx, hzero⟩ := exists_zero_of_mem (B.map L.mkQ) (by omega) (by omega)
    (by omega) β hβ
  set μ' := (μc : Fin r → k) with hμ'def
  have hμ'0 : μ' ≠ 0 := fun h => hμc (Subtype.ext h)
  have hμ'M : μ' ∈ M := μc.2.1
  have hμ't : μ' t = 0 := μc.2.2
  have hnot : μ' ∉ k ∙ μ := by
    intro h
    obtain ⟨e, he⟩ := Submodule.mem_span_singleton.mp h
    have : e * μ t = 0 := by
      rw [← hμ't, ← he]
      rfl
    have he0 : e = 0 := (mul_eq_zero.mp this).resolve_right ht
    exact hμ'0 (by rw [← he, he0, zero_smul])
  obtain ⟨c, hc⟩ : ∃ c : k, c • ν = μ' * a x := by
    have hmem : μ' * a x ∈ L := by
      have : L.mkQ (μ' * a x) = 0 := hzero
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact Submodule.mem_span_singleton.mp hmem
  by_cases hξx : ξ x = 0
  · -- then `c = 0`, and `μ'` itself is a zero divisor outside `kμ`
    have hc0 : c = 0 := by
      obtain ⟨s, hs⟩ : ∃ s, ν s ≠ 0 := by
        by_contra h
        push Not at h
        exact hν0 (funext h)
      have hμx : μ * a x = 0 := by rw [hlin x, hξx, zero_smul]
      have hs' : ν s = μ s * a w s := rfl
      have hμs : μ s ≠ 0 := fun h => hs (by rw [hs', h, zero_mul])
      have hax : a x s = 0 := by
        have := congrFun hμx s
        simp only [Pi.mul_apply, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left hμs
      have := congrFun hc s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hax, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hs
    exact hnot (huniq μ' hμ'M hμ'0 x hx (by rw [← hc, hc0, zero_smul]))
  · -- then `μ' − (c / ξ(x)) μ` is a zero divisor outside `kμ`
    set e := c / ξ x
    have hz : (μ' - e • μ) * a x = 0 := by
      rw [sub_mul, smul_mul_assoc, hlin x, ← hc, smul_smul, div_mul_cancel₀ c hξx, sub_self]
    have hne : μ' - e • μ ≠ 0 := fun h =>
      hnot (Submodule.mem_span_singleton.mpr ⟨e, (sub_eq_zero.mp h).symm⟩)
    have hmem := huniq _ (M.sub_mem hμ'M (M.smul_mem e hμM)) hne x hx hz
    apply hnot
    have := (k ∙ μ).add_mem hmem ((k ∙ μ).smul_mem e (Submodule.mem_span_singleton_self μ))
    rwa [sub_add_cancel] at this

/-- **Satz Z over an algebraically closed field** (prose §6.2). Let `(SN)` hold, all
`A_t ≠ 0`, `dim X ≥ 3` and `dim X ≤ dim Y + 1`. If `μ ⊙ a(x) ∈ b(Y) + kϑ` for all `μ ∈ M`,
`x ∈ X`, then `dim M ≤ dim Y − dim X + 2`. -/
theorem satzZ_closed [IsAlgClosed k] [FiniteDimensional k X] (hSN : SN a b) (hA : AllNonzero a) (hn : 3 ≤ finrank k X)
    (hnm : finrank k X ≤ finrank k Y + 1) (M : Submodule k (Fin r → k)) (ϑ : Fin r → k)
    (hM : ∀ μ ∈ M, ∀ x, μ * a x ∈ LinearMap.range b ⊔ k ∙ ϑ) :
    finrank k M + finrank k X ≤ finrank k Y + 2 := by
  by_cases hϑ : ϑ ∈ LinearMap.range b
  · have hle : LinearMap.range b ⊔ k ∙ ϑ ≤ LinearMap.range b :=
      sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr hϑ)
    have := satzZ_closed_B hSN hA (by omega) hnm M (fun μ hμ x => hle (hM μ hμ x))
    omega
  · exact satzZ_closed_of_notMem hSN hA hn hnm M hϑ hM

end Closed

/-! ## Descent: from `F̄` to `F` -/

section Descent

variable {F : Type*} [Field F] {L : Type*} [Field L] [Algebra F L]

/-- **Descent.** A linear system with coefficients in `F` that has a nonzero solution over an
extension field `L` has a nonzero solution over `F`. -/
theorem exists_ne_zero_mulVec_of_map {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ F) {v : κ → L} (hv : v ≠ 0) (h : A.map (algebraMap F L) *ᵥ v = 0) :
    ∃ u : κ → F, u ≠ 0 ∧ A *ᵥ u = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hker : LinearMap.ker (Matrix.toLin' A) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra hne
    exact hcon u hne (by rwa [Matrix.toLin'_apply] at hu)
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  have hNA : (LinearMap.toMatrix' G * A : Matrix κ κ F) = 1 := by
    have := congrArg LinearMap.toMatrix' hG
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  have hmap : ((LinearMap.toMatrix' G).map (algebraMap F L) * A.map (algebraMap F L) :
      Matrix κ κ L) = 1 := by
    rw [← Matrix.map_mul, hNA, Matrix.map_one _ (map_zero _) (map_one _)]
  apply hv
  calc v = ((LinearMap.toMatrix' G).map (algebraMap F L) * A.map (algebraMap F L)) *ᵥ v := by
        rw [hmap, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- Coordinatewise `algebraMap F L`. -/
def up {ι : Type*} (v : ι → F) : ι → L := fun i => algebraMap F L (v i)

theorem up_apply {ι : Type*} (v : ι → F) (i : ι) : up (L := L) v i = algebraMap F L (v i) :=
  rfl

theorem up_mul {ι : Type*} (v w : ι → F) : up (L := L) (v * w) = up v * up w := by
  funext i
  simp [up]

/-- Scalar extension of a linear map `F^n → F^r` to `L^n → L^r`. -/
def bc {n r : ℕ} (a : (Fin n → F) →ₗ[F] (Fin r → F)) : (Fin n → L) →ₗ[L] (Fin r → L) :=
  Matrix.toLin' ((LinearMap.toMatrix' a).map (algebraMap F L))

theorem bc_apply {n r : ℕ} (a : (Fin n → F) →ₗ[F] (Fin r → F)) (v : Fin n → L) :
    bc a v = (LinearMap.toMatrix' a).map (algebraMap F L) *ᵥ v := Matrix.toLin'_apply _ _

theorem bc_up {n r : ℕ} (a : (Fin n → F) →ₗ[F] (Fin r → F)) (x : Fin n → F) :
    bc (L := L) a (up x) = up (a x) := by
  funext t
  rw [bc_apply, up_apply, ← LinearMap.toMatrix'_mulVec, RingHom.map_mulVec]
  rfl

/-- The row mask `t ↦ if P t then A t else 0`. -/
def mask {R : Type*} [Zero R] {ι κ : Type*} (P : ι → Prop) [DecidablePred P]
    (A : Matrix ι κ R) : Matrix ι κ R :=
  Matrix.of fun t j => if P t then A t j else 0

theorem mask_mulVec {R : Type*} [CommRing R] {ι κ : Type*} [Fintype κ] (P : ι → Prop)
    [DecidablePred P] (A : Matrix ι κ R) (v : κ → R) (t : ι) :
    (mask P A *ᵥ v) t = if P t then (A *ᵥ v) t else 0 := by
  by_cases h : P t <;> simp [mask, Matrix.mulVec, dotProduct, h]

theorem mask_map {R S : Type*} [CommRing R] [CommRing S] {ι κ : Type*} (P : ι → Prop)
    [DecidablePred P] (A : Matrix ι κ R) (f : R →+* S) :
    (mask P A).map f = mask P (A.map f) := by
  ext t j
  by_cases h : P t <;> simp [mask, h]

variable {n m r : ℕ} {a : (Fin n → F) →ₗ[F] (Fin r → F)} {b : (Fin m → F) →ₗ[F] (Fin r → F)}

/-- (SN) survives scalar extension (support argument with `exists_ne_zero_mulVec_of_map`). -/
theorem SN_bc (hSN : SN a b) : SN (bc (L := L) a) (bc b) := by
  classical
  intro x y hxy
  by_contra hne
  push Not at hne
  obtain ⟨hx, hy⟩ := hne
  let P : Fin r → Prop := fun t => bc (L := L) a x t = 0
  obtain ⟨u, hu, hAu⟩ := exists_ne_zero_mulVec_of_map (mask P (LinearMap.toMatrix' a)) hx (by
    rw [mask_map]
    funext t
    rw [mask_mulVec, ← bc_apply]
    split_ifs with h
    · exact h
    · rfl)
  obtain ⟨v, hv, hBv⟩ := exists_ne_zero_mulVec_of_map (mask (fun t => ¬ P t)
      (LinearMap.toMatrix' b)) hy (by
    rw [mask_map]
    funext t
    rw [mask_mulVec, ← bc_apply, Pi.zero_apply]
    by_cases h : P t
    · rw [ite_eq_right (not_not.mpr h)]
    · rw [ite_eq_left h]
      have := congrFun hxy t
      simp only [Pi.mul_apply, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left h)
  rcases hSN u v (by
    funext t
    simp only [Pi.mul_apply, Pi.zero_apply]
    by_cases h : P t
    · have := congrFun hAu t
      rw [mask_mulVec, ite_eq_left h, LinearMap.toMatrix'_mulVec, Pi.zero_apply] at this
      rw [this, zero_mul]
    · have := congrFun hBv t
      rw [mask_mulVec, ite_eq_left h, LinearMap.toMatrix'_mulVec, Pi.zero_apply] at this
      rw [this, mul_zero]) with h | h
  · exact hu h
  · exact hv h

theorem allNonzero_bc (hA : AllNonzero a) : AllNonzero (bc (L := L) a) := by
  intro t
  obtain ⟨x, hx⟩ := hA t
  refine ⟨up x, ?_⟩
  rw [bc_up, up_apply]
  exact (map_ne_zero _).mpr hx

theorem linearIndependent_up {d : ℕ} {v : Fin d → Fin r → F} (hv : LinearIndependent F v) :
    LinearIndependent L (fun i => up (L := L) (v i)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  have hg0 : g ≠ 0 := fun h => hi₀ (by rw [h, Pi.zero_apply])
  let V : Matrix (Fin r) (Fin d) F := Matrix.of fun t i => v i t
  have hV : V.map (algebraMap F L) *ᵥ g = 0 := by
    funext t
    have := congrFun hg t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, up_apply, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, V, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨u, hu, hVu⟩ := exists_ne_zero_mulVec_of_map V hg0 hV
  apply hu
  funext i
  refine hv u ?_ i
  funext t
  have := congrFun hVu t
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, V, Pi.zero_apply] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The scalar extension of a subspace `M ⊆ F^r`: the `L`-span of a basis of `M`. -/
def subBC (M : Submodule F (Fin r → F)) : Submodule L (Fin r → L) :=
  Submodule.span L (Set.range fun i => up (L := L) ((Module.finBasis F M i : M) : Fin r → F))

theorem finrank_subBC (M : Submodule F (Fin r → F)) :
    finrank L (subBC (L := L) M) = finrank F M := by
  have hli : LinearIndependent F (fun i => ((Module.finBasis F M i : M) : Fin r → F)) :=
    (Module.finBasis F M).linearIndependent.map' M.subtype (Submodule.ker_subtype M)
  rw [subBC, finrank_span_eq_card (linearIndependent_up hli), Fintype.card_fin]

/-- Products with `F`-coefficients in `S` stay in `S̄` after scalar extension. -/
theorem subBC_le_prodSub {S : Submodule F (Fin r → F)} {S' : Submodule L (Fin r → L)}
    (hS : ∀ s ∈ S, up (L := L) s ∈ S') {M : Submodule F (Fin r → F)} (hM : M ≤ prodSub a S) :
    subBC (L := L) M ≤ prodSub (bc (L := L) a) S' := by
  classical
  rw [subBC, Submodule.span_le]
  rintro _ ⟨i, rfl⟩ x
  set μ := ((Module.finBasis F M i : M) : Fin r → F)
  have hμ : μ ∈ M := (Module.finBasis F M i).2
  have hx : x = ∑ j, x j • up (L := L) (Pi.single j (1 : F)) := by
    funext t
    simp [up, Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, mul_smul_comm, bc_up, ← up_mul]
  exact S'.smul_mem _ (hS _ (hM hμ _))

theorem up_mem_sup {ϑ s : Fin r → F} (hs : s ∈ LinearMap.range b ⊔ F ∙ ϑ) :
    up (L := L) s ∈ LinearMap.range (bc (L := L) b) ⊔ L ∙ up ϑ := by
  obtain ⟨u, ⟨y, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have : up (L := L) (b y + c • ϑ) = bc b (up y) + algebraMap F L c • up ϑ := by
    rw [bc_up]
    funext t
    simp [up, Algebra.smul_def]
  rw [this]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

end Descent

/-! ## Satz Z over every field -/

section AnyField

variable {F : Type*} [Field F] {n m r : ℕ} (a : (Fin n → F) →ₗ[F] (Fin r → F))
  (b : (Fin m → F) →ₗ[F] (Fin r → F))

/-- **Satz Z** (prose §6.2, for `X = F^n`, `Y = F^m` over any field `F`). Let (SN) hold, all
`A_t ≠ 0`, `n ≥ 3` and `m ≥ n − 1`. If `μ ⊙ a(x) ∈ b(Y) + Fϑ` for all `μ ∈ M` and `x`, then
`dim M ≤ m − n + 2`. The bilinear bound is used over `AlgebraicClosure F`. -/
theorem satzZ (hSN : SN a b) (hA : AllNonzero a) (hn : 3 ≤ n) (hnm : n ≤ m + 1)
    (M : Submodule F (Fin r → F)) (ϑ : Fin r → F)
    (hM : ∀ μ ∈ M, ∀ x, μ * a x ∈ LinearMap.range b ⊔ F ∙ ϑ) :
    finrank F M + n ≤ m + 2 := by
  have h := satzZ_closed (k := AlgebraicClosure F) (SN_bc hSN) (allNonzero_bc hA)
    (by rw [Module.finrank_fin_fun]; exact hn)
    (by rw [Module.finrank_fin_fun, Module.finrank_fin_fun]; exact hnm)
    (subBC M) (up ϑ) (subBC_le_prodSub (fun s hs => up_mem_sup hs) hM)
  rwa [finrank_subBC, Module.finrank_fin_fun, Module.finrank_fin_fun] at h

/-! ### The case `⟨4,2,5⟩` -/

/-- Satz Z for `⟨4,2,5⟩`: `dim M ≤ 3`. -/
theorem satzZ425 (a : (Fin 4 → F) →ₗ[F] (Fin r → F)) (b : (Fin 5 → F) →ₗ[F] (Fin r → F))
    (hSN : SN a b) (hA : AllNonzero a) (M : Submodule F (Fin r → F)) (ϑ : Fin r → F)
    (hM : ∀ μ ∈ M, ∀ x, μ * a x ∈ LinearMap.range b ⊔ F ∙ ϑ) : finrank F M ≤ 3 := by
  have := satzZ a b hSN hA (by norm_num) (by norm_num) M ϑ hM
  omega

end AnyField

end

end SatzZ425

#print axioms SatzZ425.zd_structure
#print axioms SatzZ425.zd_unique
#print axioms SatzZ425.satzZ_closed_B
#print axioms SatzZ425.satzZ_closed_of_notMem
#print axioms SatzZ425.satzZ_closed
#print axioms SatzZ425.exists_ne_zero_mulVec_of_map
#print axioms SatzZ425.SN_bc
#print axioms SatzZ425.finrank_subBC
#print axioms SatzZ425.satzZ
#print axioms SatzZ425.satzZ425
