module

public import YangBounds.SquareEquality

@[expose] public section

/-!
# Square formats `⟨n,2,n⟩`: the common kernel forces a symmetry `E`, `μ`

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: from the common kernel to the symmetry `E`, `μ`; input to the generic point of
`SquareGeneric.lean`. Needed for the end theorems `yang_plus_one_all`, `plus_one_bundle`
(`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-quadrat/SquareSymm.lean` (stage 1 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Source: the proof proposal `erkundung/n2n/chatgpt-allgemeiner-gemeinsamer-kern.md`, §2.1
(“Der Isomorphismus E aus dem gemeinsamen Kern”), and the building plan
`erkundung/n2n/claude/lean-bauplan.md`, §3.2.

This file generalises `SatzB444.lemmaV'` (Lemma V′, `⟨4,2,4⟩`) from `Fin 4` to `Fin (d + 1)`,
with the same proof. The square shape `m = n = d + 1` is used exactly once: the map `g` below is
an endomorphism of `K^{d+1}` and so, being injective, an automorphism (prose (7)).

## Notation (as in `YangN4Haupt.lean` and `SatzB444.lean`)

* `a_t = (α_t(e_{i,0}))_i` is `avecsSq alg t`;
* `b_t(y) = β_t(emb y)`, `emb y = (0; y)`;
* `Ψ(u, y)_t = (a_t·u) b_t(y)`; `f_i = φ alg i`, `J = J alg`, `F_i = Fq alg i`.

## Main results

* `IsSymmSq alg`: there are an automorphism `e` of `K^{d+1}` and scalars `μ_t` with
  `b_t(e y) = μ_t (a_t·y)` (prose (S), with `E = e`; `μ_t = 0` is allowed in the definition).
* `isSymmSq_of_common_kernel`: (N1), (N2) and a common kernel vector give `IsSymmSq`.
* `isSymmSq_of_length`: for `n = d + 1 ≥ 5` and `r ≤ n² + 3n − 3`, every normalized
  decomposition is symmetric (with `Square.exists_common_kernel`).

## Deviation from the prose

The prose shows in addition that `b_t(y_*) ≠ 0`, i.e. `μ_t ≠ 0` for all `t`. This is not
needed here and not proved; the later Satz C (stage 2) allows `μ_t = 0`, as
`SatzC444Kern.satzC_kern` does.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace Square

open Module YangN4Haupt

universe u

section Symm

variable {K : Type u} [Field K] {d r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 (d + 1) r)

/-- `a_t = (α_t(e_{i,0}))_i ∈ K^{d+1}`. -/
def avecsSq (t : Fin r) : Fin (d + 1) → K := fun i => alg.alpha t (eA i 0)

theorem φ_apply_apply_sq (i : Fin (d + 1)) (y : Fin (d + 1) → K) (t : Fin r) :
    φ alg i y t = avecsSq alg t i * alg.beta t (emb y) := rfl

/-- (N1) in coordinates: `a_{t,0} ≠ 0`. -/
theorem avecsSq_zero_ne (h1 : SN1 alg) (t : Fin r) : avecsSq alg t 0 ≠ 0 := h1 t

theorem emb_ne_zero_sq {y : Fin (d + 1) → K} (hy : y ≠ 0) :
    (emb y : Matrix (Fin 2) (Fin (d + 1)) K) ≠ 0 := by
  intro h
  apply hy
  apply emb_injective (K := K) (m := d + 1)
  rw [h, map_zero]

/-- **(Ψ1)** from (N2): if `(a_t·u) b_t(y) = 0` for all `t` and `y ≠ 0`, then `u = 0`. -/
theorem psi_nonsing_sq (h2 : SN2 alg) (u y : Fin (d + 1) → K) (hy : y ≠ 0)
    (h : ∀ t, (∑ i, u i * avecsSq alg t i) * alg.beta t (emb y) = 0) : u = 0 := by
  have hli := h2 (emb y) (emb_ne_zero_sq hy)
  rw [Fintype.linearIndependent_iff] at hli
  funext i
  apply hli u
  funext t
  have := h t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← this, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  show u j * (alg.alpha t (eA j 0) * alg.beta t (emb y)) = _
  simp only [avecsSq]
  ring

/-- **Symmetric** (prose (S)): there are an automorphism `e` of `K^{d+1}` and scalars `μ_t`
with `β_t(emb (e y)) = μ_t (a_t · y)`. -/
def IsSymmSq : Prop :=
  ∃ (e : (Fin (d + 1) → K) ≃ₗ[K] (Fin (d + 1) → K)) (μ : Fin r → K),
    ∀ t y, alg.beta t (emb (e y)) = μ t * ∑ i, y i * avecsSq alg t i

/-- **Lemma V′ for `n = d + 1`** (prose §2.1): under (N1), (N2), a common kernel vector
`x ≠ 0` of `F_1, …, F_d` forces the symmetry. -/
theorem isSymmSq_of_common_kernel (h1 : SN1 alg) (h2 : SN2 alg) (x : Fin (d + 1) → K)
    (hx : x ≠ 0) (hN : ∀ i, Fq alg i x = 0) : IsSymmSq alg := by
  classical
  -- `f_j(x) ∈ J = f_0(U)` for every `j` (prose: `Ψ(X, y_*) ⊆ J`)
  have hz : ∀ j : Fin (d + 1), ∃ z, φ alg 0 z = φ alg j x := by
    intro j
    refine Fin.cases ⟨x, rfl⟩ (fun i => ?_) j
    have h0 := hN i
    have : φ alg i.succ x ∈ J alg := by
      rw [← π_eq_zero_iff]
      exact h0
    obtain ⟨z, hz⟩ := this
    exact ⟨z, hz⟩
  choose z hz using hz
  -- `g(u) = ∑ u_j z_j`
  let g : (Fin (d + 1) → K) →ₗ[K] (Fin (d + 1) → K) :=
    { toFun := fun u => ∑ j, u j • z j
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.smul_sum, smul_smul] }
  have hg : ∀ u, g u = ∑ j, u j • z j := fun _ => rfl
  -- key identity: `a_{t,0} b_t(g u) = (a_t·u) b_t(x)`
  have key : ∀ u t, avecsSq alg t 0 * alg.beta t (emb (g u)) =
      (∑ i, u i * avecsSq alg t i) * alg.beta t (emb x) := by
    intro u t
    have h := congrFun (congrArg (φ alg 0) (hg u)) t
    rw [map_sum] at h
    simp only [map_smul] at h
    rw [Finset.sum_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul, hz] at h
    rw [← φ_apply_apply_sq, h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [φ_apply_apply_sq]
    ring
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    apply psi_nonsing_sq alg h2 u x hx
    intro t
    rw [← key u t, hu, map_zero, map_zero, mul_zero]
  refine ⟨LinearEquiv.ofInjectiveEndo g hinj, fun t => alg.beta t (emb x) / avecsSq alg t 0, ?_⟩
  intro t y
  have hk := key y t
  have ha := avecsSq_zero_ne alg h1 t
  show alg.beta t (emb (g y)) = _
  field_simp
  rw [mul_comm, hk]
  ring

/-- **Every normalized decomposition of `⟨n,2,n⟩` of length `r ≤ n² + 3n − 3`, `n = d + 1 ≥ 5`,
is symmetric** (prose §1.4 and §2.1 together). -/
theorem isSymmSq_of_length (h1 : SN1 alg) (h2 : SN2 alg) (hd : 4 ≤ d)
    (hr : r + 3 ≤ (d + 1) * (d + 1) + 3 * (d + 1)) : IsSymmSq alg := by
  obtain ⟨y, hy, hN⟩ := exists_common_kernel alg h1 h2 hd hr
  exact isSymmSq_of_common_kernel alg h1 h2 y hy hN

end Symm

end Square
end YangBounds

/-! ## Axiom check (output appears in the build log)

Expected for each: `[propext, Classical.choice, Quot.sound]`. -/

#print axioms YangBounds.Square.arith_square
#print axioms YangBounds.Square.exists_common_kernel
#print axioms YangBounds.Square.isSymmSq_of_common_kernel
#print axioms YangBounds.Square.isSymmSq_of_length
