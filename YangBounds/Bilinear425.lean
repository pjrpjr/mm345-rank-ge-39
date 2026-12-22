module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

/-!
# The bilinear dimension bound

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the bilinear dimension bound, used by `Z425.lean`. Needed for the end theorems
`yang_plus_one_all`, `plus_one_bundle`, `rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425/Bilinear425.lean`. Declarations that no end theorem needs were
removed in the clean-up round; sources, plans, tasks and stage names below refer to that origin.

Source: `erkundung/chatgpt-425-geschlossene-beweisfassung.md`, §6.1, third auxiliary lemma, and
the route sketched in `erkundung/n2n/opus-bestandsaufnahme-lean-425.md`, §2.3.

Statement: over an algebraically closed field `k`, a bilinear map `β : V × W → U` with
`0 < dim V`, `0 < dim W` and `dim U + 2 ≤ dim V + dim W` has a zero `β v w = 0` with `v ≠ 0`
and `w ≠ 0`.

## Proof

Let `A = k[z_ij]` (`i < p`, `j < q`), `B = k[u_i, w_j]` and `segre : A → B`, `z_ij ↦ u_i w_j`.
The Segre ring is `T = A ⧸ ker segre`; it is noetherian.

1. *Chain.* Give every variable of `B` a rank: `u_i ↦ i` and `w_j ↦ j + p - 1` for `i, j ≥ 1`,
   `u_0 ↦ p + q - 1`, `w_0 ↦ p + q`. For `t : ℕ` let `kill t : B → B` send the variables of
   rank `≤ t` to `0`, and `Q t ⊆ T` the kernel of `kill t ∘ segre`. These are primes (kernels
   into a domain), increasing in `t`, and `Q t < Q (t+1)` for `t + 1 ≤ p + q - 1` (witness: a
   `z_ij` whose two variables have minimal rank `t + 1`). Hence
   `height (Q (p+q-1)) ≥ p + q - 1`. This is the explicit chain of the sketch, with `Q 0 = ⊥`
   in front; no dimension theory is used.
2. *Height theorem.* The forms `f_l = ∑ b_lij z_ij` lie in `𝔪 = Q (p+q-1)`. A minimal prime
   `P` over `(f_1, …, f_N)` below `𝔪` has height `≤ N < p + q - 1`, so `𝔪 ⊄ P`.
3. *Nullstellensatz.* Instead of the Jacobson property in `T` the proof pulls `P` back to
   `P' ⊆ A` and uses `vanishingIdeal (zeroLocus P') = P'`. If the only zero of `P'` were `0`,
   then `P'` would contain every polynomial vanishing at `0`, hence `𝔪 ≤ P`. So `P'` has a zero
   `c ≠ 0`. It kills `ker segre` (all `2 × 2` minors) and every `f_l`.
4. *Rank one.* A nonzero matrix `c` with vanishing `2 × 2` minors is `u ⊗ w` with `u, w ≠ 0`,
   and `β u w = ∑ b_lij c_ij = 0`.

## Main results

* `exists_coeffs_zero`: the coordinate form (step 1 to 3).
* `exists_ne_zero_bilin_eq_zero_fin`: for `β : k^p →ₗ k^q →ₗ k^N`.
* `exists_ne_zero_bilin_eq_zero`: for finite-dimensional `V`, `W`, `U`; used in Satz Z
  (`Z425.lean`).
-/

open MvPolynomial

namespace Bilinear425

noncomputable section

variable (k : Type*) [Field k] (p q : ℕ)

/-! ### The Segre ring and the chain of primes -/

/-- The rank of a variable of `k[u, w]`; the variables of rank `≤ t` are killed at level `t`. -/
def rk : Fin p ⊕ Fin q → ℕ
  | .inl i => if i.val = 0 then p + q - 1 else i.val
  | .inr j => if j.val = 0 then p + q else j.val + p - 1

lemma rk_inl_zero (hp : 0 < p) : rk p q (Sum.inl ⟨0, hp⟩) = p + q - 1 := by simp [rk]

lemma rk_inl_pos (i : Fin p) (hi : i.val ≠ 0) : rk p q (Sum.inl i) = i.val := by simp [rk, hi]

lemma rk_inr_zero (hq : 0 < q) : rk p q (Sum.inr ⟨0, hq⟩) = p + q := by simp [rk]

lemma rk_inr_pos (j : Fin q) (hj : j.val ≠ 0) : rk p q (Sum.inr j) = j.val + p - 1 := by
  simp [rk, hj]

lemma rk_inl_le (i : Fin p) : rk p q (Sum.inl i) ≤ p + q - 1 := by
  by_cases hi : i.val = 0
  · simp [rk, hi]
  · rw [rk_inl_pos p q i hi]
    omega

/-- `z_ij ↦ u_i w_j`. -/
def segre : MvPolynomial (Fin p × Fin q) k →ₐ[k] MvPolynomial (Fin p ⊕ Fin q) k :=
  aeval fun ij => X (Sum.inl ij.1) * X (Sum.inr ij.2)

/-- Set the variables of rank `≤ t` to zero. -/
def kill (t : ℕ) : MvPolynomial (Fin p ⊕ Fin q) k →ₐ[k] MvPolynomial (Fin p ⊕ Fin q) k :=
  aeval fun v => if rk p q v ≤ t then 0 else X v

/-- The ideal of relations of the Segre ring. -/
abbrev segreKer : Ideal (MvPolynomial (Fin p × Fin q) k) := RingHom.ker (segre k p q)

/-- The Segre ring `k[u_i w_j]`, as a quotient of `k[z_ij]`. -/
abbrev SegreRing := MvPolynomial (Fin p × Fin q) k ⧸ segreKer k p q

lemma kill_comp {t s : ℕ} (h : t ≤ s) : (kill k p q s).comp (kill k p q t) = kill k p q s := by
  apply MvPolynomial.algHom_ext
  intro v
  by_cases h1 : rk p q v ≤ t
  · have h2 : rk p q v ≤ s := h1.trans h
    simp [kill, h1, h2]
  · by_cases h2 : rk p q v ≤ s <;> simp [kill, h1, h2]

lemma kill_segre_X (t : ℕ) (i : Fin p) (j : Fin q) :
    kill k p q t (segre k p q (X (i, j))) = 0 ↔
      rk p q (Sum.inl i) ≤ t ∨ rk p q (Sum.inr j) ≤ t := by
  simp only [segre, kill, aeval_X, map_mul]
  split_ifs with h1 h2 h2 <;>
    simp [h1, h2, X_ne_zero]

/-- The ring hom `T → k[u, w]` of level `t`. -/
def levelHom (t : ℕ) : SegreRing k p q →+* MvPolynomial (Fin p ⊕ Fin q) k :=
  Ideal.Quotient.lift (segreKer k p q) ((kill k p q t).comp (segre k p q)).toRingHom
    (fun a ha => by
      have : segre k p q a = 0 := ha
      simp [this])

/-- The prime of level `t`. -/
def lvl (t : ℕ) : Ideal (SegreRing k p q) := RingHom.ker (levelHom k p q t)

instance lvl_isPrime (t : ℕ) : (lvl k p q t).IsPrime := RingHom.ker_isPrime _

lemma mk_mem_lvl (t : ℕ) (a : MvPolynomial (Fin p × Fin q) k) :
    Ideal.Quotient.mk _ a ∈ lvl k p q t ↔ kill k p q t (segre k p q a) = 0 :=
  RingHom.mem_ker

lemma lvl_mono {t s : ℕ} (h : t ≤ s) : lvl k p q t ≤ lvl k p q s := by
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [mk_mem_lvl] at hx ⊢
  rw [← kill_comp k p q h, AlgHom.comp_apply, hx, map_zero]

/-- A variable pair of minimal rank `t + 1`, for every level step below `p + q - 1`. -/
lemma exists_witness (hp : 1 ≤ p) (hq : 1 ≤ q) {t : ℕ} (ht : t + 1 ≤ p + q - 1) :
    ∃ (i : Fin p) (j : Fin q), min (rk p q (Sum.inl i)) (rk p q (Sum.inr j)) = t + 1 := by
  by_cases h1 : t + 1 ≤ p - 1
  · refine ⟨⟨t + 1, by omega⟩, ⟨0, by omega⟩, ?_⟩
    rw [rk_inl_pos p q _ (by simp), rk_inr_zero p q (by omega)]
    simp only
    omega
  · by_cases h2 : t + 1 < p + q - 1
    · refine ⟨⟨0, by omega⟩, ⟨t + 2 - p, by omega⟩, ?_⟩
      rw [rk_inl_zero p q (by omega), rk_inr_pos p q _ (by simp; omega)]
      simp only
      omega
    · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ?_⟩
      rw [rk_inl_zero p q (by omega), rk_inr_zero p q (by omega)]
      omega

lemma lvl_lt_succ (hp : 1 ≤ p) (hq : 1 ≤ q) {t : ℕ} (ht : t + 1 ≤ p + q - 1) :
    lvl k p q t < lvl k p q (t + 1) := by
  refine lt_of_le_of_ne (lvl_mono k p q (Nat.le_succ t)) fun heq => ?_
  obtain ⟨i, j, hij⟩ := exists_witness p q hp hq ht
  have hin : Ideal.Quotient.mk (segreKer k p q) (X (i, j)) ∈ lvl k p q (t + 1) := by
    rw [mk_mem_lvl, kill_segre_X]
    omega
  rw [← heq, mk_mem_lvl, kill_segre_X] at hin
  omega

/-- The chain of primes of length `p + q - 1`. -/
def chain (hp : 1 ≤ p) (hq : 1 ≤ q) : LTSeries (PrimeSpectrum (SegreRing k p q)) :=
  LTSeries.mk (p + q - 1) (fun i => ⟨lvl k p q i.val, inferInstance⟩) (by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    change lvl k p q i.val < lvl k p q (i.val + 1)
    exact lvl_lt_succ k p q hp hq (by omega))

/-- `height (Q (p + q - 1)) ≥ p + q - 1`. -/
lemma le_height_top (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ((p + q - 1 : ℕ) : ℕ∞) ≤ (lvl k p q (p + q - 1)).height := by
  have h := Order.length_le_height_last (p := chain k p q hp hq)
  have hl : (chain k p q hp hq).last = ⟨lvl k p q (p + q - 1), inferInstance⟩ := by
    rfl
  rw [hl] at h
  rw [PrimeSpectrum.height_eq_orderHeight ⟨lvl k p q (p + q - 1), inferInstance⟩]
  simpa [chain] using h

/-- Every `z_ij` lies in the top level. -/
lemma mk_X_mem_top (i : Fin p) (j : Fin q) :
    Ideal.Quotient.mk (segreKer k p q) (X (i, j)) ∈ lvl k p q (p + q - 1) := by
  rw [mk_mem_lvl, kill_segre_X]
  exact Or.inl (rk_inl_le p q i)

/-- At the origin, `kill ∘ segre` is invisible. -/
lemma aeval_zero_kill_segre (t : ℕ) (a : MvPolynomial (Fin p × Fin q) k) :
    aeval (0 : Fin p ⊕ Fin q → k) (kill k p q t (segre k p q a)) =
      aeval (0 : Fin p × Fin q → k) a := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro ij
  simp only [segre, kill, AlgHom.comp_apply, aeval_X, map_mul]
  split_ifs <;> simp

/-! ### The coordinate form -/

/-- **Coordinate form.** `N` linear forms in the `z_ij` with `N + 2 ≤ p + q` have a common
nonzero zero `c` with vanishing `2 × 2` minors. -/
theorem exists_coeffs_zero [IsAlgClosed k] (hp : 1 ≤ p) (hq : 1 ≤ q) {N : ℕ}
    (hN : N + 2 ≤ p + q) (b : Fin N → Fin p × Fin q → k) :
    ∃ c : Fin p × Fin q → k, c ≠ 0 ∧
      (∀ i i' j j', c (i, j) * c (i', j') = c (i, j') * c (i', j)) ∧
      ∀ l, ∑ ij, b l ij * c ij = 0 := by
  classical
  set π := Ideal.Quotient.mk (segreKer k p q)
  let f : Fin N → MvPolynomial (Fin p × Fin q) k := fun l => ∑ ij, C (b l ij) * X ij
  set top := lvl k p q (p + q - 1)
  have hf_top : ∀ l, π (f l) ∈ top := by
    intro l
    simp only [f, map_sum, map_mul]
    refine Ideal.sum_mem _ fun ij _ => Ideal.mul_mem_left _ _ ?_
    exact mk_X_mem_top k p q ij.1 ij.2
  let s : Finset (SegreRing k p q) := Finset.univ.image fun l => π (f l)
  have hI : Ideal.span (s : Set (SegreRing k p q)) ≤ top := by
    rw [Ideal.span_le]
    intro x hx
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨l, rfl⟩ := hx
    exact hf_top l
  obtain ⟨P, hP, hPtop⟩ := Ideal.exists_minimalPrimes_le hI
  have hPprime : P.IsPrime := hP.1.1
  have hPh : P.height ≤ N := by
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP).trans ?_
    exact_mod_cast (Finset.card_image_le.trans (by simp))
  -- the top level is not contained in `P`
  have hnot : ¬ top ≤ P := by
    intro h
    have hEq : P = top := le_antisymm hPtop h
    have h1 : ((p + q - 1 : ℕ) : ℕ∞) ≤ top.height := le_height_top k p q hp hq
    rw [← hEq] at h1
    have h2 := h1.trans hPh
    have : p + q - 1 ≤ N := by exact_mod_cast h2
    omega
  -- pull back to `k[z]` and use the Nullstellensatz
  set P' := P.comap π
  have hP'prime : P'.IsPrime := Ideal.comap_isPrime π P
  have hNS : vanishingIdeal k (zeroLocus k P') = P' := by
    rw [vanishingIdeal_zeroLocus_eq_radical, hP'prime.radical]
  have hc : ∃ c ∈ zeroLocus k P', c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hnot
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ P' := by
      rw [← hNS, mem_vanishingIdeal_iff]
      intro c hc
      rw [hcon c hc, ← aeval_zero_kill_segre k p q (p + q - 1) a]
      rw [mk_mem_lvl] at hx
      rw [hx, map_zero]
    exact ha
  obtain ⟨c, hcP, hc0⟩ := hc
  refine ⟨c, hc0, ?_, ?_⟩
  · intro i i' j j'
    have hmem : X (i, j) * X (i', j') - X (i, j') * X (i', j) ∈ P' := by
      change π _ ∈ P
      have : π (X (i, j) * X (i', j') - X (i, j') * X (i', j)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        change segre k p q _ = 0
        simp only [segre, map_sub, map_mul, aeval_X]
        ring
      rw [this]
      exact P.zero_mem
    have := hcP _ hmem
    simp only [map_sub, map_mul, aeval_X] at this
    exact sub_eq_zero.mp this
  · intro l
    have hmem : f l ∈ P' := by
      change π (f l) ∈ P
      apply hP.1.2
      apply Ideal.subset_span
      simp [s]
    have := hcP _ hmem
    simpa [f, map_sum, map_mul, aeval_X, aeval_C] using this

/-! ### Rank one -/

/-- A nonzero matrix with vanishing `2 × 2` minors is an outer product of nonzero vectors. -/
lemma exists_outer {c : Fin p × Fin q → k} (hc : c ≠ 0)
    (hmin : ∀ i i' j j', c (i, j) * c (i', j') = c (i, j') * c (i', j)) :
    ∃ u : Fin p → k, u ≠ 0 ∧ ∃ w : Fin q → k, w ≠ 0 ∧ ∀ i j, c (i, j) = u i * w j := by
  obtain ⟨⟨i₀, j₀⟩, h0⟩ : ∃ ij, c ij ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  refine ⟨fun i => c (i, j₀), fun h => h0 (congrFun h i₀), fun j => c (i₀, j) / c (i₀, j₀),
    fun h => ?_, fun i j => ?_⟩
  · have := congrFun h j₀
    simp only [Pi.zero_apply, div_self h0] at this
    exact one_ne_zero this
  · have := hmin i i₀ j j₀
    field_simp
    linear_combination this

/-! ### Bilinear forms -/

/-- **Bilinear dimension bound, coordinate spaces.** -/
theorem exists_ne_zero_bilin_eq_zero_fin [IsAlgClosed k] {p q N : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hN : N + 2 ≤ p + q) (β : (Fin p → k) →ₗ[k] (Fin q → k) →ₗ[k] (Fin N → k)) :
    ∃ u : Fin p → k, u ≠ 0 ∧ ∃ w : Fin q → k, w ≠ 0 ∧ β u w = 0 := by
  let b : Fin N → Fin p × Fin q → k := fun l ij => β (Pi.single ij.1 1) (Pi.single ij.2 1) l
  obtain ⟨c, hc0, hmin, hzero⟩ := exists_coeffs_zero k p q hp hq hN b
  obtain ⟨u, hu, w, hw, hcuw⟩ := exists_outer k p q hc0 hmin
  refine ⟨u, hu, w, hw, ?_⟩
  have hu' : u = ∑ i, u i • Pi.single i (1 : k) := by
    ext x; simp [Finset.sum_apply, Pi.single_apply]
  have hw' : w = ∑ j, w j • Pi.single j (1 : k) := by
    ext x; simp [Finset.sum_apply, Pi.single_apply]
  have hexp : β u w = ∑ i, ∑ j, (u i * w j) • β (Pi.single i 1) (Pi.single j 1) := by
    conv_lhs => rw [hu', hw']
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  funext l
  have := hzero l
  rw [hexp]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← this, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [b, hcuw, mul_comm]

/-- **Bilinear dimension bound.** Over an algebraically closed field, a bilinear map
`V × W → U` with `0 < dim V`, `0 < dim W` and `dim U + 2 ≤ dim V + dim W` has a zero with both
arguments nonzero. -/
theorem exists_ne_zero_bilin_eq_zero [IsAlgClosed k] {V W U : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (hV : 0 < Module.finrank k V) (hW : 0 < Module.finrank k W)
    (hN : Module.finrank k U + 2 ≤ Module.finrank k V + Module.finrank k W)
    (β : V →ₗ[k] W →ₗ[k] U) :
    ∃ v : V, v ≠ 0 ∧ ∃ w : W, w ≠ 0 ∧ β v w = 0 := by
  let eV := (Module.finBasis k V).equivFun
  let eW := (Module.finBasis k W).equivFun
  let eU := (Module.finBasis k U).equivFun
  let β' := (β.compl₁₂ eV.symm.toLinearMap eW.symm.toLinearMap).compr₂ eU.toLinearMap
  obtain ⟨u, hu, w, hw, h⟩ := exists_ne_zero_bilin_eq_zero_fin k hV hW hN β'
  refine ⟨eV.symm u, by simpa using hu, eW.symm w, by simpa using hw, ?_⟩
  have : eU (β (eV.symm u) (eW.symm w)) = 0 := h
  simpa using this

end

end Bilinear425
