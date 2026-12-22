module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.N4Quotient
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section

/-!
# `⟨4,2,m⟩`: the matrix pencil `f₁ + λg`, (MP) and (MPmix)

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the matrix pencil lemmas (MP), (MPmix), used by `N4Defect.lean`. Needed for
the end theorems `yang_plus_one_all`, `stapleton_plus_one_all`, `plus_one_bundle`
(`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-n4/N4Pencil.lean` (stage 3 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Source: the proof proposal `erkundung/n2n/chatgpt-n4-beweisfassung.md`, §4.1, first paragraph
(block form, the Schur complement argument, (MP), (MPmix)).

## Block form without blocks

The prose fixes complements `U = P ⊕ N_U`, `Q = I ⊕ Q'` and writes `f_1 = diag(1_P, 0)`,
`f_i = (A_i B_i; C_i Z_i)`. Here the blocks are not chosen; their products are read off
coordinate-free. For `n ∈ N = ker f_1`:
* `Z_g n = 0` says `g n ∈ I = im f_1`;
* `B_g n` is a `p` with `f_1 p = g n` (unique modulo `N`), and `C_g B_g n = 0` says `g p ∈ I`;
* `A_g B_g n` is a `p'` with `f_1 p' = g p`, and `C_g A_g B_g n = 0` says `g p' ∈ I`.
Since `g(N) ⊆ I`, none of these statements depends on the choice of `p`, `p'`.

## Main results

* `finite_not_injective_add_smul`, `finite_finrank_range_lt`: for `T`, `S` on a
  finite-dimensional space, `rk (T + λS) < rk T` for only finitely many `λ` (the polynomial
  argument in `λ`, here via the finitely many eigenvalues of an endomorphism).
* `pencil_apply_sum`: the telescoping identity
  `(f + λg)(∑_{j ≤ k} (-λ)^j p_j) = -(-λ)^{k+1} g(p_k)` along a chain `f p_{j+1} = g p_j`.
* `pencil_chain`: if `rk (f + λg) ≤ rk f` for all `λ` in an infinite field, then along every
  chain `p_0 ∈ ker f`, `f p_{j+1} = g p_j` (`j < k`) one has `g p_k ∈ im f`. This is the
  vanishing of the Schur complement `λZ_g − λ²C_g(1 + λA_g)⁻¹B_g` in all orders:
  `Z_g = 0` (`k = 0`), `C_g A_g^{k-1} B_g = 0` (`k ≥ 1`).
* `mp_Z`, `mp_CB`, `mp_CAB`, `mp_single`, `mp_mix`: (MP) and (MPmix) for a family
  `f_1, …, f_{d+1}` (Lean: `f 0, …, f d`) none of whose combinations has rank larger than
  `rk f_1`.

The application to `f_j = f_{w_j}` on `U = Y/D` is in `N4Defect.lean` (`n4_pencil_bound`).
-/

namespace YangBounds
namespace N4

open Module YangN4Haupt Rect Square
open YangN4Lemma13 (quotF)

universe u v w

/-! ## The polynomial argument in `λ` -/

section Generic

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {W : Type w} [AddCommGroup W] [Module K W]

/-- If `T` is injective, then `T + λS` is injective for all but finitely many `λ`. -/
theorem finite_not_injective_add_smul [FiniteDimensional K V] {T : V →ₗ[K] W} (S : V →ₗ[K] W)
    (hT : Function.Injective T) :
    Set.Finite {c : K | ¬ Function.Injective (T + c • S)} := by
  obtain ⟨L, hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  set E : Module.End K V := L ∘ₗ S
  refine ((Module.End.finite_hasEigenvalue E).image fun μ => -μ⁻¹).subset ?_
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hc
    simpa using hT
  rw [← LinearMap.ker_eq_bot, ← ne_eq, Submodule.ne_bot_iff] at hc
  obtain ⟨v, hv, hv0⟩ := hc
  refine ⟨-c⁻¹, ?_, by simp⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv0⟩)
  have h1 : T v + c • S v = 0 := by simpa using hv
  have h2 := congrArg L h1
  have hLT : L (T v) = v := by simpa using LinearMap.congr_fun hL v
  rw [map_add, map_smul, map_zero, hLT] at h2
  have h3 : E v = L (S v) := rfl
  rw [h3]
  have h4 : c • L (S v) = -v := eq_neg_of_add_eq_zero_right h2
  calc L (S v) = c⁻¹ • (c • L (S v)) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    _ = -c⁻¹ • v := by rw [h4, smul_neg, neg_smul]

/-- **Lower semicontinuity of the rank along a line**: `rk (T + λS) < rk T` holds for only
finitely many `λ`. -/
theorem finite_finrank_range_lt [FiniteDimensional K V] (T S : V →ₗ[K] W) :
    Set.Finite {c : K | finrank K (LinearMap.range (T + c • S)) <
      finrank K (LinearMap.range T)} := by
  obtain ⟨P, hP⟩ := (LinearMap.ker T).exists_isCompl
  have hinj : Function.Injective (T ∘ₗ P.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hxT : (x : V) ∈ LinearMap.ker T := hx
    exact Subtype.ext ((Submodule.disjoint_def.mp hP.disjoint) _ hxT x.2)
  refine (finite_not_injective_add_smul (S ∘ₗ P.subtype) hinj).subset ?_
  intro c hc hinj'
  simp only [Set.mem_ofPred_eq] at hc
  have hP' : finrank K P = finrank K (LinearMap.range T) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hP
    have h2 := LinearMap.finrank_range_add_finrank_ker T
    omega
  have hcomp : (T + c • S) ∘ₗ P.subtype = T ∘ₗ P.subtype + c • (S ∘ₗ P.subtype) := by
    ext x
    simp
  have h3 : finrank K (LinearMap.range ((T + c • S) ∘ₗ P.subtype)) = finrank K P := by
    rw [hcomp]
    exact LinearMap.finrank_range_of_inj hinj'
  have h4 : finrank K (LinearMap.range ((T + c • S) ∘ₗ P.subtype)) ≤
      finrank K (LinearMap.range (T + c • S)) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  omega

end Generic

/-! ## The pencil `f + λg` and its chains -/

section Pencil

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : Type w} [AddCommGroup Q] [Module K Q]

/-- **Telescoping along a chain**: if `f p_0 = 0` and `f p_{j+1} = g p_j` for `j < k`, then
`(f + λg)(∑_{j ≤ k} (-λ)^j p_j) = -(-λ)^{k+1} g(p_k)`. -/
theorem pencil_apply_sum (f g : V →ₗ[K] Q) (c : K) (p : ℕ → V) (h0 : f (p 0) = 0) :
    ∀ k, (∀ j < k, f (p (j + 1)) = g (p j)) →
      (f + c • g) (∑ j ∈ Finset.range (k + 1), (-c) ^ j • p j) = -((-c) ^ (k + 1)) • g (p k)
  | 0, _ => by simp [h0]
  | k + 1, hs => by
    rw [Finset.sum_range_succ, map_add,
      pencil_apply_sum f g c p h0 k fun j hj => hs j (by omega), map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, hs k (by omega)]
    simp only [smul_add, smul_smul, pow_succ]
    module

/-- **(MP) in all orders.** Over an infinite field, if `rk (f + λg) ≤ rk f` for every `λ`, then
along every chain `p_0 ∈ ker f`, `f p_{j+1} = g p_j` (`j < k`) one has `g p_k ∈ im f`.

In the block form of the prose this is the vanishing of the Schur complement
`λZ_g − λ²C_g(1 + λA_g)⁻¹B_g` coefficient by coefficient: `Z_g = 0` is `k = 0`,
`C_g A_g^{k-1} B_g = 0` is `k ≥ 1`. -/
theorem pencil_chain [Infinite K] [FiniteDimensional K V] [FiniteDimensional K Q]
    {f g : V →ₗ[K] Q}
    (hρ : ∀ c : K, finrank K (LinearMap.range (f + c • g)) ≤ finrank K (LinearMap.range f))
    (p : ℕ → V) (k : ℕ) (h0 : f (p 0) = 0) (hs : ∀ j < k, f (p (j + 1)) = g (p j)) :
    g (p k) ∈ LinearMap.range f := by
  by_contra hk
  set v := g (p k) with hv
  let T : V × K →ₗ[K] Q :=
    f ∘ₗ LinearMap.fst K V K + LinearMap.toSpanSingleton K Q v ∘ₗ LinearMap.snd K V K
  let S : V × K →ₗ[K] Q := g ∘ₗ LinearMap.fst K V K
  have hT : ∀ u a, T (u, a) = f u + a • v := fun u a => by simp [T]
  have hTS : ∀ (c : K) u a, (T + c • S) (u, a) = (f + c • g) u + a • v := fun c u a => by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hT, S, LinearMap.comp_apply,
      LinearMap.fst_apply]
    abel
  have hlt : finrank K (LinearMap.range f) < finrank K (LinearMap.range T) := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne ?_ fun h => hk ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨(u, 0), by simp [hT]⟩
    · rw [h]
      exact ⟨(0, 1), by simp [hT]⟩
  have hle : ∀ c : K, c ≠ 0 →
      finrank K (LinearMap.range (T + c • S)) ≤ finrank K (LinearMap.range f) := by
    intro c hc
    refine le_trans (Submodule.finrank_mono ?_) (hρ c)
    have hvc : v ∈ LinearMap.range (f + c • g) := by
      have hne : -((-c) ^ (k + 1)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr hc))
      refine ⟨(-((-c) ^ (k + 1)))⁻¹ • ∑ j ∈ Finset.range (k + 1), (-c) ^ j • p j, ?_⟩
      rw [map_smul, pencil_apply_sum f g c p h0 k hs, smul_smul, inv_mul_cancel₀ hne,
        one_smul]
    rintro _ ⟨⟨u, a⟩, rfl⟩
    rw [hTS]
    exact Submodule.add_mem _ ⟨u, rfl⟩ (Submodule.smul_mem _ a hvc)
  obtain ⟨c, hc⟩ := ((finite_finrank_range_lt T S).union (Set.finite_singleton (0 : K))
    ).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    not_or, not_lt] at hc
  have := hle c hc.2
  omega

end Pencil

/-! ## (MP) and (MPmix) for a family with maximal first rank -/

section MP

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : Type w} [AddCommGroup Q] [Module K Q] {d : ℕ}

/-- If no combination of the `f_i` has larger rank than `f_0`, then
`rk (f_0 + λg) ≤ rk f_0` for every combination `g = ∑ γ_i f_i` and every `λ`. -/
theorem pencil_of_max {f : Fin (d + 1) → V →ₗ[K] Q}
    (hmax : ∀ γ, rkComb f γ ≤ finrank K (LinearMap.range (f 0))) (γ : Fin (d + 1) → K)
    (c : K) :
    finrank K (LinearMap.range (f 0 + c • ∑ i, γ i • f i)) ≤
      finrank K (LinearMap.range (f 0)) := by
  have h : f 0 + c • ∑ i, γ i • f i =
      ∑ i, ((Pi.single 0 1 : Fin (d + 1) → K) + c • γ) i • f i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      Finset.smul_sum, smul_smul]
    congr 1
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [h]
  exact hmax _

variable [Infinite K] [FiniteDimensional K V] [FiniteDimensional K Q]
  {f : Fin (d + 1) → V →ₗ[K] Q} (hmax : ∀ γ, rkComb f γ ≤ finrank K (LinearMap.range (f 0)))
include hmax

/-- **(MP), `Z_g = 0`**: every combination `g` maps `N = ker f_0` into `I = im f_0`. -/
theorem mp_Z (γ : Fin (d + 1) → K) :
    (LinearMap.ker (f 0)).map (∑ i, γ i • f i) ≤ LinearMap.range (f 0) := by
  rintro _ ⟨n, hn, rfl⟩
  exact pencil_chain (pencil_of_max hmax γ) (fun _ => n) 0 hn (fun j hj => absurd hj (by omega))

/-- **(MP), `C_g B_g = 0`**: for `n ∈ N` and `f_0 p = g n`, `g p ∈ I`. -/
theorem mp_CB (γ : Fin (d + 1) → K) {n p : V} (hn : f 0 n = 0)
    (hp : f 0 p = (∑ i, γ i • f i) n) : (∑ i, γ i • f i) p ∈ LinearMap.range (f 0) :=
  pencil_chain (pencil_of_max hmax γ) (fun j => if j = 0 then n else p) 1 (by simpa using hn)
    (fun j hj => by obtain rfl : j = 0 := by omega
                    simpa using hp)

/-- **(MP), `C_g A_g B_g = 0`**: for `n ∈ N`, `f_0 p = g n` and `f_0 p' = g p`, `g p' ∈ I`. -/
theorem mp_CAB (γ : Fin (d + 1) → K) {n p p' : V} (hn : f 0 n = 0)
    (hp : f 0 p = (∑ i, γ i • f i) n) (hp' : f 0 p' = (∑ i, γ i • f i) p) :
    (∑ i, γ i • f i) p' ∈ LinearMap.range (f 0) :=
  pencil_chain (pencil_of_max hmax γ) (fun j => if j = 0 then n else if j = 1 then p else p') 2
    (by simpa using hn)
    (fun j hj => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simpa using hp
      · simpa using hp')

omit [Infinite K] [FiniteDimensional K V] [FiniteDimensional K Q] hmax in
/-- A single map `f_i` is the combination `γ = e_i`. -/
theorem sum_single_smul (i : Fin (d + 1)) :
    (∑ j, (Pi.single i (1 : K) : Fin (d + 1) → K) j • f j) = f i := by
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **(MP) for the single maps**: `f_i(N) ⊆ I` and `C_i B_i = 0`. -/
theorem mp_single (i : Fin (d + 1)) :
    (LinearMap.ker (f 0)).map (f i) ≤ LinearMap.range (f 0) ∧
      ∀ n p : V, f 0 n = 0 → f 0 p = f i n → f i p ∈ LinearMap.range (f 0) := by
  have h := mp_Z hmax (Pi.single i 1)
  rw [sum_single_smul] at h
  refine ⟨h, fun n p hn hp => ?_⟩
  have h' := mp_CB hmax (Pi.single i 1) hn (p := p) (by rw [sum_single_smul]; exact hp)
  rwa [sum_single_smul] at h'

omit [Infinite K] [FiniteDimensional K V] [FiniteDimensional K Q] hmax in
/-- The combination `f_i + f_j`. -/
theorem sum_single_add_single_smul (i j : Fin (d + 1)) :
    (∑ k, ((Pi.single i (1 : K) + Pi.single j 1 : Fin (d + 1) → K)) k • f k) = f i + f j := by
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **(MPmix)** `C_i B_j + C_j B_i = 0` (prose: `C_2 B_3 + C_3 B_2 = 0`): for `n ∈ N`,
`f_0 p_i = f_i n` and `f_0 p_j = f_j n`, the vector `f_i p_j + f_j p_i` lies in `I`. -/
theorem mp_mix (i j : Fin (d + 1)) {n p_i p_j : V} (hn : f 0 n = 0)
    (hpi : f 0 p_i = f i n) (hpj : f 0 p_j = f j n) :
    f i p_j + f j p_i ∈ LinearMap.range (f 0) := by
  have hsum := mp_CB hmax (Pi.single i 1 + Pi.single j 1) hn (p := p_i + p_j)
    (by rw [sum_single_add_single_smul i j, map_add, hpi, hpj, LinearMap.add_apply])
  rw [sum_single_add_single_smul i j] at hsum
  have hi := (mp_single hmax i).2 n p_i hn hpi
  have hj := (mp_single hmax j).2 n p_j hn hpj
  have h := Submodule.sub_mem _ (Submodule.sub_mem _ hsum hi) hj
  convert h using 1
  simp only [LinearMap.add_apply, map_add]
  abel

end MP

end N4
end YangBounds

#print axioms YangBounds.N4.finite_not_injective_add_smul
#print axioms YangBounds.N4.finite_finrank_range_lt
#print axioms YangBounds.N4.pencil_apply_sum
#print axioms YangBounds.N4.pencil_chain
#print axioms YangBounds.N4.pencil_of_max
#print axioms YangBounds.N4.mp_Z
#print axioms YangBounds.N4.mp_CB
#print axioms YangBounds.N4.mp_CAB
#print axioms YangBounds.N4.mp_single
#print axioms YangBounds.N4.mp_mix
