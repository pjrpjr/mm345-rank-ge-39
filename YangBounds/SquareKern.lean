module

public import YangBounds.SatzC444Kern
public import Mathlib.Order.Sym2
public import Mathlib.Data.Sym.Card

@[expose] public section

/-!
# Square formats `⟨n,2,n⟩`: the algebraic core of Satz C for every `n`

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the algebraic core of Satz C for every `n`, used at the generic point of
`SquareGeneric.lean`. Needed for the end theorems `yang_plus_one_all`, `plus_one_bundle`
(`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-quadrat/SquareKern.lean` (stage 2 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Sources: the proof proposal `erkundung/n2n/chatgpt-allgemeiner-gemeinsamer-kern.md`, §2.2
(polar return identity (9)), §2.3 (dimension of the quadrics, (10), (11)) and §2.4 (the quadric
is impossible, (12), also in characteristic 2); the building plan
`erkundung/n2n/claude/lean-bauplan.md`, §3.3.

This file generalises `SatzC444Kern.satzC_kern` (`⟨4,2,4⟩`, `r ≤ 25`) from `Fin 4` to
`Fin (d + 1)`, `n = d + 1`, with the same proof. The only new part is the counting lemma
`two_mul_card_UTIdx` (`2 · #{i ≤ j} = n(n+1)`), which replaces `card_UTIdx = 10` (`decide`);
it is derived from `Sym2.sortEquiv` and `Sym2.card` of Mathlib.

## Statement (`satzC_kern_sq`)

Let `F` be a field with a derivation `D`, and `alg` a decomposition of `⟨n,2,n⟩` over `F` of
length `r` with `2r < n(3n+1)` whose linear forms are constant under `D`. Let `p, v ∈ F²` with
`p·v = 0` and `(Dp)·v ≠ 0`. If there are an injective linear map `E` of `Fⁿ` and scalars `μ_t`
with `β_t(v (E x)ᵀ) = μ_t α_t(x pᵀ)` for all `t`, `x` (proposal (S)), and every term with
`β_t(v ·ᵀ) = 0` also has `β_t((Dv) ·ᵀ) = 0`, then `False`.

For `r ≤ n² + 3n − 3` and `n ≥ 4` the bound `2r < n(3n+1)` holds, since
`n(3n+1) − 2(n² + 3n − 3) = n² − 5n + 6 = (n − 2)(n − 3) > 0`.

## Deviations from the proposal (as in `SatzC444Kern`)

1. `μ_t ≠ 0` is not assumed; terms with `μ_t = 0` are handled by the hypothesis `hb`.
2. The quadric is found in the kernel of `q ↦ (μ_t q(a_t))_t`, whose image lies in `ker W`
   (dimension `r − n²`), not in `P`.
3. Derivation of (S) instead of `d/dz` on `K(z)`; the field `F` is, in stage 3, the function
   field of the generic point.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace Square

open Module YangN4Haupt Matrix
open YangN3Teil2 (outer outer_apply outer_mul outer_smul_right basisVec)
open SatzC444 (IsDeriv outer_zero_left)

universe u

section Core

variable {F : Type u} [Field F] {d r : ℕ} (alg : BilinearAlgorithm F (d + 1) 2 (d + 1) r)

/-- **(D)** for `⟨n,2,n⟩`, `n = d + 1`: `∑_t α_t(u qᵀ) β_t(z wᵀ) C_t = (q·z) u wᵀ`. -/
theorem identD (u : Fin (d + 1) → F) (q z : Fin 2 → F) (w : Fin (d + 1) → F) :
    ∑ t, (alg.alpha t (outer u q) * alg.beta t (outer z w)) • alg.coeff t =
      (q ⬝ᵥ z) • outer u w := by
  rw [← alg.correct, outer_mul]
  have h : q ᵥ* outer z w = (q ⬝ᵥ z) • w := by
    ext l
    simp only [Matrix.vecMul, dotProduct, outer_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, outer_smul_right]

/-- The quadratic form `q_Q(x) = ∑_{a,b} Q_{ab} x_a x_b`. -/
def qf (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (x : Fin (d + 1) → F) : F :=
  ∑ a, ∑ b, Q a b * (x a * x b)

theorem qf_add (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (x y : Fin (d + 1) → F) :
    qf Q (x + y) = qf Q x + qf Q y + ∑ a, ∑ b, (Q a b + Q b a) * (x a * y b) := by
  have h1 : ∀ a b, Q a b * ((x + y) a * (x + y) b) =
      Q a b * (x a * x b) + Q a b * (y a * y b) + Q a b * (x a * y b) +
        Q a b * (y a * x b) := by
    intro a b; simp only [Pi.add_apply]; ring
  have h2 : ∑ a, ∑ b, Q a b * (y a * x b) = ∑ a, ∑ b, Q b a * (x a * y b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have h3 : ∑ a, ∑ b, (Q a b + Q b a) * (x a * y b) =
      ∑ a, ∑ b, Q a b * (x a * y b) + ∑ a, ∑ b, Q b a * (x a * y b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [qf, h1, Finset.sum_add_distrib]
  rw [h3, h2]
  ring

theorem qf_smul (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (c : F) (x : Fin (d + 1) → F) :
    qf Q (c • x) = c ^ 2 * qf Q x := by
  simp only [qf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem qf_basisVec (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (i : Fin (d + 1)) :
    qf Q (basisVec i) = Q i i := by
  simp [qf, YangN3Teil2.basisVec]

/-- The `n(n+1)/2` coordinates of an upper triangular `n × n` matrix, `n = d + 1`. -/
abbrev UTIdx (d : ℕ) := {ij : Fin (d + 1) × Fin (d + 1) // ij.1 ≤ ij.2}

/-- **Counting lemma**: `2 · #{(i, j) : i ≤ j} = n(n+1)` for `n = d + 1` (via `Sym2`). -/
theorem two_mul_card_UTIdx (d : ℕ) : 2 * Fintype.card (UTIdx d) = (d + 1) * (d + 1 + 1) := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin (d + 1))), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel]
  have h2 : 2 ∣ (d + 1 + 1) * (d + 1) := by
    rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self (d + 1)).two_dvd
  rw [Nat.mul_div_cancel' h2, Nat.mul_comm]

/-- Upper triangular matrices, parametrised by their `n(n+1)/2` entries. -/
def UT : (UTIdx d → F) →ₗ[F] Matrix (Fin (d + 1)) (Fin (d + 1)) F where
  toFun c := Matrix.of fun i j => if h : i ≤ j then c ⟨(i, j), h⟩ else 0
  map_add' c c' := by
    ext i j
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' a c := by
    ext i j
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem UT_apply (c : UTIdx d → F) (i j : Fin (d + 1)) :
    UT c i j = if h : i ≤ j then c ⟨(i, j), h⟩ else 0 := rfl

/-- An upper triangular matrix `Q` with `Q + Qᵀ = 0` and zero diagonal is zero. -/
theorem UT_eq_zero (c : UTIdx d → F) (hs : ∀ i j, UT c i j + UT c j i = 0)
    (hd : ∀ i, UT c i i = 0) : c = 0 := by
  funext ⟨⟨i, j⟩, h⟩
  have h' : i ≤ j := h
  show c ⟨(i, j), h⟩ = 0
  rcases lt_or_eq_of_le h' with hlt | rfl
  · have h1 := hs i j
    have h2 : UT c j i = 0 := by
      rw [UT_apply, dite_eq_right (not_le.mpr hlt)]
    rw [h2, add_zero, UT_apply, dite_eq_left h'] at h1
    exact h1
  · have h1 := hd i
    rw [UT_apply, dite_eq_left le_rfl] at h1
    exact h1

/-- Entry `(i, j)` of `∑_{a,b} Q_{ab} (e_a X_bᵀ + e_b X_aᵀ)`. -/
theorem contr_entry (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (X : Fin (d + 1) → Fin (d + 1) → F)
    (i j : Fin (d + 1)) :
    (∑ a, ∑ b, Q a b • (outer (basisVec a) (X b) + outer (basisVec b) (X a))) i j =
      ∑ b, (Q i b + Q b i) * X b j := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, outer_apply, smul_eq_mul,
    YangN3Teil2.basisVec, mul_add, Finset.sum_add_distrib, add_mul]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  · rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp

variable {D : F → F}

/-- **Satz C, algebraic core for `⟨n,2,n⟩`, `n = d + 1`** (proposal §2.2–§2.4, at one point of a
field with a derivation). The length bound `2r < n(3n+1)` says `dim ker W = r − n² < n(n+1)/2`,
the number of quadratic monomials. See the module documentation. -/
theorem satzC_kern_sq (hD : IsDeriv D) (hr : 2 * r < (d + 1) * (3 * (d + 1) + 1))
    (hα : ∀ t i j, D (alg.alpha t (unitMatrix i j)) = 0)
    (hβ : ∀ t i j, D (alg.beta t (unitMatrix i j)) = 0)
    (p v : Fin 2 → F) (hpv : p ⬝ᵥ v = 0) (hc : (fun j => D (p j)) ⬝ᵥ v ≠ 0)
    (hb : ∀ t, (∀ z, alg.beta t (outer v z) = 0) →
      ∀ z, alg.beta t (outer (fun j => D (v j)) z) = 0)
    (E : (Fin (d + 1) → F) →ₗ[F] (Fin (d + 1) → F)) (hE : Function.Injective E) (μ : Fin r → F)
    (hS : ∀ t x, alg.beta t (outer v (E x)) = μ t * alg.alpha t (outer x p)) : False := by
  classical
  -- the constant `c = p·Dv = -(Dp·v) ≠ 0`
  have hc' : p ⬝ᵥ (fun j => D (v j)) ≠ 0 := by
    have h0 : D (p ⬝ᵥ v) = 0 := by rw [hpv, hD.map_zero]
    rw [hD.map_dotProduct] at h0
    intro h
    apply hc
    linear_combination h0 - h
  have hcrel : (fun j => D (p j)) ⬝ᵥ v = -(p ⬝ᵥ (fun j => D (v j))) := by
    have h0 : D (p ⬝ᵥ v) = 0 := by rw [hpv, hD.map_zero]
    rw [hD.map_dotProduct] at h0
    linear_combination h0
  set Dp : Fin 2 → F := fun j => D (p j) with hDp
  set Dv : Fin 2 → F := fun j => D (v j) with hDv
  -- notation: `a_t = (α_t(e_a pᵀ))_a`, columns of `E` and their derivatives
  set av : Fin r → Fin (d + 1) → F := fun t a => alg.alpha t (outer (basisVec a) p) with hav
  set Ec : Fin (d + 1) → Fin (d + 1) → F := fun b => E (basisVec b) with hEc
  set Ec' : Fin (d + 1) → Fin (d + 1) → F := fun b k => D (E (basisVec b) k) with hEc'
  -- (S') : the derivative of (S) at `x = e_b`
  have hS' : ∀ t b, alg.beta t (outer Dv (Ec b)) + alg.beta t (outer v (Ec' b)) =
      μ t * alg.alpha t (outer (basisVec b) Dp) + D (μ t) * av t b := by
    intro t b
    have h := congrArg D (hS t (basisVec b))
    rw [hD.form_outer _ (hβ t), hD.mul, hD.form_outer _ (hα t), hD.basisVec,
      outer_zero_left, map_zero, zero_add] at h
    exact h
  -- terms with `μ_t = 0`
  have hzero : ∀ t, μ t = 0 → (∀ z, alg.beta t (outer Dv z) = 0) ∧ ∀ b, D (μ t) * av t b = 0 := by
    intro t ht
    have hsurj : Function.Surjective E := LinearMap.injective_iff_surjective.mp hE
    have hv0 : ∀ z, alg.beta t (outer v z) = 0 := by
      intro z
      obtain ⟨x, rfl⟩ := hsurj z
      rw [hS, ht, zero_mul]
    have hDv0 := hb t hv0
    refine ⟨hDv0, fun b => ?_⟩
    have h := hS' t b
    rw [hDv0, hv0, zero_add,
      show μ t * alg.alpha t (outer (basisVec b) Dp) = 0 by rw [ht, zero_mul], zero_add] at h
    exact h.symm
  -- (Kl) for `u = e_a`, `x = e_b`
  have hKl : ∀ a b, ∑ t, (D (μ t) * (av t a * av t b)) • alg.coeff t =
      (p ⬝ᵥ Dv) • (outer (basisVec a) (Ec b) + outer (basisVec b) (Ec a)) := by
    intro a b
    have key : ∀ t, D (μ t) * (av t a * av t b) =
        alg.alpha t (outer (basisVec a) p) * alg.beta t (outer Dv (Ec b)) +
          alg.alpha t (outer (basisVec a) p) * alg.beta t (outer v (Ec' b)) -
          alg.alpha t (outer (basisVec b) Dp) * alg.beta t (outer v (Ec a)) := by
      intro t
      have h1 := hS' t b
      have h2 := hS t (basisVec a)
      simp only [hav] at h1 ⊢
      linear_combination (-alg.alpha t (outer (basisVec a) p)) * h1 +
        alg.alpha t (outer (basisVec b) Dp) * h2
    simp_rw [key, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [identD, identD, identD, hpv, hcrel, zero_smul, add_zero, neg_smul, sub_neg_eq_add,
      smul_add]
  -- the quadric: the map `c ↦ (μ_t q(a_t))_t` lands in `ker W`
  let ev : (UTIdx d → F) →ₗ[F] (Fin r → F) :=
    { toFun := fun c t => μ t * qf (UT c) (av t)
      map_add' := fun c c' => by
        funext t
        simp only [map_add, Pi.add_apply, qf, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
          mul_add]
      map_smul' := fun a c => by
        funext t
        simp only [map_smul, Pi.smul_apply, qf, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring }
  have hev : LinearMap.range ev ≤ LinearMap.ker (W alg) := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    show ∑ t, (μ t * qf (UT c) (av t)) • alg.coeff t = 0
    have h1 : ∀ t, μ t * qf (UT c) (av t) =
        ∑ a, ∑ b, UT c a b * (alg.alpha t (outer (basisVec a) p) *
          alg.beta t (outer v (Ec b))) := by
      intro t
      simp only [qf, Finset.mul_sum, hEc, hS, hav]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    simp_rw [h1, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp_rw [← smul_smul (UT c a b)]
    rw [← Finset.smul_sum, identD, hpv, zero_smul, smul_zero]
  have hdimW : finrank F (LinearMap.ker (W alg)) + (d + 1) * (d + 1) = r := G3 alg
  have hrange := Submodule.finrank_mono hev
  have hcard := two_mul_card_UTIdx d
  have hker : LinearMap.ker ev ≠ ⊥ := by
    intro h
    have h1 := LinearMap.finrank_range_add_finrank_ker ev
    rw [h, finrank_bot, Module.finrank_fintype_fun_eq_card] at h1
    -- `2 · dim ker W = 2r − 2n² < n(n+1) = 2 · #UTIdx`
    have e : (d + 1) * (3 * (d + 1) + 1) = 2 * ((d + 1) * (d + 1)) + (d + 1) * (d + 1 + 1) := by
      ring
    omega
  obtain ⟨c, hcker, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hcker
  set Q := UT c with hQ
  have hq0 : ∀ t, μ t * qf Q (av t) = 0 := fun t => congrFun hcker t
  -- every term of the contracted (Kl) vanishes
  have hDq : ∀ t, D (μ t) * qf Q (av t) = 0 := by
    intro t
    by_cases ht : μ t = 0
    · have h := (hzero t ht).2
      simp only [qf, Finset.mul_sum]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      have : D (μ t) * (Q a b * (av t a * av t b)) = Q a b * ((D (μ t) * av t a) * av t b) := by
        ring
      rw [this, h a, zero_mul, mul_zero]
    · rw [(mul_eq_zero.mp (hq0 t)).resolve_left ht, mul_zero]
  -- contract (Kl) with `Q`: `(Q + Qᵀ) Eᵀ = 0`
  have hsum : ∑ a, ∑ b, Q a b • ∑ t, (D (μ t) * (av t a * av t b)) • alg.coeff t = 0 := by
    have h1 : ∀ t, ∑ a, ∑ b, Q a b • ((D (μ t) * (av t a * av t b)) • alg.coeff t) = 0 := by
      intro t
      simp_rw [smul_smul, ← Finset.sum_smul]
      have e : ∑ a, ∑ b, Q a b * (D (μ t) * (av t a * av t b)) = D (μ t) * qf Q (av t) := by
        simp only [qf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [e, hDq t, zero_smul]
    calc ∑ a, ∑ b, Q a b • ∑ t, (D (μ t) * (av t a * av t b)) • alg.coeff t
        = ∑ a, ∑ t, ∑ b, Q a b • ((D (μ t) * (av t a * av t b)) • alg.coeff t) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [Finset.smul_sum]
          exact Finset.sum_comm
      _ = ∑ t, ∑ a, ∑ b, Q a b • ((D (μ t) * (av t a * av t b)) • alg.coeff t) :=
          Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun t _ => h1 t
  have hcontr : ∑ a, ∑ b, Q a b •
      (outer (basisVec a) (Ec b) + outer (basisVec b) (Ec a)) = 0 := by
    have h : (p ⬝ᵥ Dv) • ∑ a, ∑ b, Q a b •
        (outer (basisVec a) (Ec b) + outer (basisVec b) (Ec a)) = 0 := by
      simp_rw [Finset.smul_sum, smul_comm (p ⬝ᵥ Dv) (Q _ _), ← hKl]
      exact hsum
    exact (smul_eq_zero.mp h).resolve_left hc'
  have hEsum : ∀ y : Fin (d + 1) → F, E y = ∑ b, y b • Ec b := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ E y]
    rfl
  have hsym : ∀ i b, Q i b + Q b i = 0 := by
    intro i
    have hrow : E (fun b => Q i b + Q b i) = 0 := by
      rw [hEsum]
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← contr_entry, hcontr]
      rfl
    have h0 : (fun b => Q i b + Q b i) = 0 := hE (by rw [hrow, map_zero])
    intro b
    exact congrFun h0 b
  -- the `a_t` with `μ_t ≠ 0` span `F^{d+1}`
  have hzeroDv : ∀ t z, μ t = 0 → alg.beta t (outer Dv z) = 0 := fun t z ht => (hzero t ht).1 z
  let Vs : Submodule F (Fin (d + 1) → F) := Submodule.span F {x | ∃ t, μ t ≠ 0 ∧ av t = x}
  have hV : Vs = ⊤ := by
    refine (eq_top_or_lt_top Vs).resolve_right fun hlt => ?_
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top Vs hlt
    set l : Fin (d + 1) → F := fun i => f (basisVec i) with hl
    have hfl : ∀ x, f x = ∑ i, x i * l i := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      rfl
    have hal : ∀ t, μ t ≠ 0 → alg.alpha t (outer l p) = 0 := by
      intro t ht
      have hmem : av t ∈ Vs := Submodule.subset_span ⟨t, ht, rfl⟩
      have h := hle hmem
      rw [LinearMap.mem_ker, hfl] at h
      rw [linearForm_outer_eq_sum' (alg.alpha t) l p, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hav]
      ring
    have hlz : ∀ z : Fin (d + 1) → F, outer l z = 0 := by
      intro z
      have h := identD alg l p Dv z
      rw [Finset.sum_eq_zero] at h
      · exact (smul_eq_zero.mp h.symm).resolve_left hc'
      · intro t _
        by_cases ht : μ t = 0
        · rw [hzeroDv t z ht, mul_zero, zero_smul]
        · rw [hal t ht, zero_mul, zero_smul]
    have hl0 : l = 0 := funext fun i => by
      have h := congrFun (congrFun (hlz (fun _ => 1)) i) 0
      simpa using h
    apply hf0
    refine LinearMap.ext fun x => ?_
    rw [hfl, hl0]
    simp
  -- `q` is additive, vanishes on the `a_t` with `μ_t ≠ 0`, hence everywhere
  have hqV : ∀ x ∈ Vs, qf Q x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      exact (mul_eq_zero.mp (hq0 t)).resolve_left ht
    | zero => simp [qf]
    | add x y _ _ hx hy =>
      rw [qf_add, hx, hy]
      simp [hsym]
    | smul a x _ hx => rw [qf_smul, hx, mul_zero]
  have hd : ∀ i, Q i i = 0 := by
    intro i
    rw [← qf_basisVec Q i]
    apply hqV
    rw [hV]
    exact Submodule.mem_top
  exact hc0 (UT_eq_zero c hsym hd)

end Core

end Square
end YangBounds

/-! ## Axiom check (output appears in the build log)

Expected for each: `[propext, Classical.choice, Quot.sound]`. -/

#print axioms YangBounds.Square.two_mul_card_UTIdx
#print axioms YangBounds.Square.satzC_kern_sq
