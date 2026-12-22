module

public import MM345.Support

@[expose] public section

/-!
# `eq:partial`, column rulings (`lem:ruling`), and component growth (`lem:component`)

Proves:
- `partial_bound` (`eq:partial`): if `colsIn alg.U I i` (`dim I = 2`) for `i ∈ G` and
  `3 ≤ finrank (suppTests alg G)`, then `3 * q + δ ≤ |G| + 3` (holds in every char, incl. char 2!).
- `line_no_test` and `plane_at_most_two`: specialized to `⟨3, 4, 5⟩`, `r ≤ 38`, using
  `R_K(⟨2, 4, 5⟩) ≥ 32`.
- `column_ruling` (`lem:ruling` for `H = P`).
- `connected_rank1_bound` (Lovitz–Petrov 2-factor theorem, self-contained 20-line proof).
- `component_growth` (`lem:component`): `2 ≤ d → d + 2 ≤ e`.
-/

namespace MM345

open scoped BigOperators Matrix
open Matrix Module

universe u

variable {K : Type u} [Field K]

private def unitMatrix {a b : ℕ} (i : Fin a) (j : Fin b) : Matrix (Fin a) (Fin b) K :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

private def perp {n : ℕ} (S : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {v | ∀ a ∈ S, a ⬝ᵥ v = 0}
  add_mem' h₁ h₂ a ha := by rw [dotProduct_add, h₁ a ha, h₂ a ha, add_zero]
  zero_mem' a _ := dotProduct_zero a
  smul_mem' c v h a ha := by rw [dotProduct_smul, h a ha, smul_zero]

private theorem finrank_add_finrank_perp {n : ℕ} (S : Submodule K (Fin n → K)) :
    finrank K S + finrank K (perp S) = n := by
  let b := Module.finBasis K S
  let f : (Fin n → K) →ₗ[K] (Fin (finrank K S) → K) := {
    toFun := fun v k => (b k).val ⬝ᵥ v
    map_add' := fun v₁ v₂ => funext fun k => dotProduct_add _ v₁ v₂
    map_smul' := fun c v => funext fun k => by simp [dotProduct_smul]
  }
  have hker : LinearMap.ker f = perp S := by
    ext v; constructor
    · intro hv a ha
      have ha' := congrArg Subtype.val (b.sum_repr ⟨a, ha⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at ha'
      rw [← ha', sum_dotProduct]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [smul_dotProduct, show (b k).val ⬝ᵥ v = 0 from congrFun hv k, smul_zero]
    · intro hv; exact funext fun k => hv (b k).val (b k).property
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
    let e := Submodule.prodEquivOfIsCompl S W hW
    let φ : (Fin n → K) →ₗ[K] K := {
      toFun := fun a => ∑ k, y k * b.repr (e.symm a).1 k
      map_add' := fun a₁ a₂ => by
        simp only [map_add, Prod.fst_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [map_smul, Prod.smul_fst, Finsupp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    }
    refine ⟨fun i => φ (Pi.single i 1), funext fun k => ?_⟩
    have hbk : (b k).val = ∑ i : Fin n, (b k).val i • Pi.single i (1 : K) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hek : (e.symm (b k).val).1 = b k := by
      have : e.symm (b k).val = (b k, 0) := by apply e.injective; simp [e]
      rw [this]
    calc (b k).val ⬝ᵥ (fun i => φ (Pi.single i 1))
        = ∑ i : Fin n, (b k).val i * φ (Pi.single i 1) := rfl
      _ = φ (∑ i : Fin n, (b k).val i • Pi.single i (1 : K)) := by
            simp only [map_sum, map_smul, smul_eq_mul]
      _ = φ (b k).val := by rw [← hbk]
      _ = y k := by
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hek, Module.Basis.repr_self,
              Finsupp.single_apply, mul_ite, mul_one, mul_zero]
            simp
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin,
    hker, Module.finrank_pi, Fintype.card_fin] at hnull
  omega

/-! ## 1. `eq:partial`: 3-dim test space supported on `G` needs `≥ 3q` terms -/

/-- Rank-2 hyperplane of `2 × 2` matrices: `D = diag(1, -1) ⊗ I_q`, `B₁ = E₁₂ ⊗ I_q`,
`B₂ = E₂₁ ⊗ I_q` give a `6q × 6q` block matrix of rank `6q` (including in characteristic 2!). -/
theorem block6q_rank_eq (q : ℕ) :
    let D : Matrix (Fin 2 × Fin q) (Fin 2 × Fin q) K :=
      Matrix.of fun ⟨r, c⟩ ⟨r', c'⟩ => if r = r' ∧ c = c' then (if r = 0 then 1 else -1) else 0
    let B1 : Matrix (Fin 2 × Fin q) (Fin 2 × Fin q) K :=
      Matrix.of fun ⟨r, c⟩ ⟨r', c'⟩ => if r = 0 ∧ r' = 1 ∧ c = c' then 1 else 0
    let B2 : Matrix (Fin 2 × Fin q) (Fin 2 × Fin q) K :=
      Matrix.of fun ⟨r, c⟩ ⟨r', c'⟩ => if r = 1 ∧ r' = 0 ∧ c = c' then 1 else 0
    let M : Matrix (Fin 3 × (Fin 2 × Fin q)) (Fin 3 × (Fin 2 × Fin q)) K :=
      Matrix.of fun ⟨i, x⟩ ⟨j, y⟩ =>
        match i, j with
        | 0, 1 => D x y | 1, 0 => -D x y
        | 0, 2 => B1 x y | 2, 0 => -B1 x y
        | 1, 2 => B2 x y | 2, 1 => -B2 x y
        | _, _ => 0
    M.rank = 6 * q := by
  intro D B1 B2 M
  -- Show `M *ᵥ v = 0 → v = 0` (injective on a `6q`-dim space ⇒ full rank `6q`)!
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv0 : ∀ i x, ∑ j : Fin 3, ∑ y : Fin 2 × Fin q, M (i, x) (j, y) * v (j, y) = 0 := by
      intro i x
      have := congrFun hv (i, x)
      simpa [Matrix.mulVecLin, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using this
    -- Write out the 3 block equations explicitly:
    have eq0 : ∀ r c, (if r = 0 then (1 : K) else -1) * v (1, (r, c)) +
        (if r = 0 then v (2, (1, c)) else 0) = 0 := by
      intro r c
      have h := hv0 0 (r, c)
      rw [Fin.sum_univ_three] at h
      simp only [M, Matrix.of_apply, D, B1, zero_mul, Finset.sum_const_zero, zero_add] at h
      have h1 : ∑ y : Fin 2 × Fin q, (if r = y.1 ∧ c = y.2 then (if r = 0 then (1 : K) else -1) else 0) * v (1, y) =
          (if r = 0 then (1 : K) else -1) * v (1, (r, c)) := by
        rw [Finset.sum_eq_single (r, c)]
        · simp
        · intro y _ hy; simp [show ¬(r = y.1 ∧ c = y.2) from fun ⟨h1, h2⟩ => hy (Prod.ext h1.symm h2.symm)]
        · simp
      have h2 : ∑ y : Fin 2 × Fin q, (if r = 0 ∧ y.1 = 1 ∧ c = y.2 then (1 : K) else 0) * v (2, y) =
          (if r = 0 then v (2, (1, c)) else 0) := by
        by_cases hr : r = 0
        · rw [Finset.sum_eq_single (1, c)]
          · simp [hr]
          · intro y _ hy; simp [show ¬(r = 0 ∧ y.1 = 1 ∧ c = y.2) from
              fun ⟨_, h1, h2⟩ => hy (Prod.ext h1 h2.symm)]
          · simp
        · simp [hr]
      rw [h1, h2] at h; exact h
    have eq1 : ∀ r c, -(if r = 0 then (1 : K) else -1) * v (0, (r, c)) +
        (if r = 1 then v (2, (0, c)) else 0) = 0 := by
      intro r c
      have h := hv0 1 (r, c)
      rw [Fin.sum_univ_three] at h
      simp only [M, Matrix.of_apply, D, B2, zero_mul, Finset.sum_const_zero, add_zero] at h
      have h1 : ∑ y : Fin 2 × Fin q, -(if r = y.1 ∧ c = y.2 then (if r = 0 then (1 : K) else -1) else 0) * v (0, y) =
          -(if r = 0 then (1 : K) else -1) * v (0, (r, c)) := by
        rw [Finset.sum_eq_single (r, c)]
        · simp
        · intro y _ hy; simp [show ¬(r = y.1 ∧ c = y.2) from fun ⟨h1, h2⟩ => hy (Prod.ext h1.symm h2.symm)]
        · simp
      have h2 : ∑ y : Fin 2 × Fin q, (if r = 1 ∧ y.1 = 0 ∧ c = y.2 then (1 : K) else 0) * v (2, y) =
          (if r = 1 then v (2, (0, c)) else 0) := by
        by_cases hr : r = 1
        · rw [Finset.sum_eq_single (0, c)]
          · simp [hr]
          · intro y _ hy; simp [show ¬(r = 1 ∧ y.1 = 0 ∧ c = y.2) from
              fun ⟨_, h1, h2⟩ => hy (Prod.ext h1 h2.symm)]
          · simp
        · simp [hr]
      rw [h1, h2] at h; exact h
    have eq2 : ∀ (r : Fin 2) c, -(if r = 0 then v (0, (1, c)) else 0) -
        (if r = 1 then v (1, (0, c)) else 0) = 0 := by
      intro r c
      have h := hv0 2 (r, c)
      rw [Fin.sum_univ_three] at h
      simp only [M, Matrix.of_apply, D, B1, B2, zero_mul, Finset.sum_const_zero, add_zero] at h
      have h1 : ∑ y : Fin 2 × Fin q, -(if r = 0 ∧ y.1 = 1 ∧ c = y.2 then (1 : K) else 0) * v (0, y) =
          -(if r = 0 then v (0, (1, c)) else 0) := by
        by_cases hr : r = 0
        · rw [Finset.sum_eq_single (1, c)]; simp [hr]
          · intro y _ hy; simp [show ¬(r = 0 ∧ y.1 = 1 ∧ c = y.2) from
              fun ⟨_, h1, h2⟩ => hy (Prod.ext h1 h2.symm)]
          · simp
        · simp [hr]
      have h2 : ∑ y : Fin 2 × Fin q, -(if r = 1 ∧ y.1 = 0 ∧ c = y.2 then (1 : K) else 0) * v (1, y) =
          -(if r = 1 then v (1, (0, c)) else 0) := by
        by_cases hr : r = 1
        · rw [Finset.sum_eq_single (0, c)]; simp [hr]
          · intro y _ hy; simp [show ¬(r = 1 ∧ y.1 = 0 ∧ c = y.2) from
              fun ⟨_, h1, h2⟩ => hy (Prod.ext h1 h2.symm)]
          · simp
        · simp [hr]
      rw [h1, h2] at h; linear_combination h
    ext ⟨i, r, c⟩
    have h00 := eq0 0 c; have h01 := eq0 1 c
    have h10 := eq1 0 c; have h11 := eq1 1 c
    have h20 := eq2 0 c; have h21 := eq2 1 c
    simp at h00 h01 h10 h11 h20 h21
    -- From `h20`: `v(0,(1,c))=0`; `h11`: `v(0,(1,c)) + v(2,(0,c))=0` ⇒ `v(2,(0,c))=0`;
    -- `h21`: `v(1,(0,c))=0`; `h00`: `v(1,(0,c)) + v(2,(1,c))=0` ⇒ `v(2,(1,c))=0`;
    -- `h01`: `v(1,(1,c))=0`; `h10`: `v(0,(0,c))=0`! Works identically in char 2!!
    fin_cases i <;> fin_cases r <;> simp only [Pi.zero_apply]
    · exact h10
    · exact h20
    · exact h21
    · exact h01
    · change v (2, 0, c) = 0; linear_combination h11 - h20
    · change v (2, 1, c) = 0; linear_combination h00 - h21
  have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
    show finrank K (LinearMap.range M.mulVecLin) = M.rank from rfl, Module.finrank_pi,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hnull
  omega

/-- A `3 × 3` skew-symmetric matrix with zero diagonal over ANY field (including char 2!) has
rank at most `2`. -/
theorem skew3_rank_le_two (x y z : K) :
    (Matrix.of fun (i j : Fin 3) =>
      match i, j with
      | 0, 1 => x | 1, 0 => -x
      | 0, 2 => y | 2, 0 => -y
      | 1, 2 => z | 2, 1 => -z
      | _, _ => 0).rank ≤ 2 := by
  let S : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j =>
    match i, j with
    | 0, 1 => x | 1, 0 => -x
    | 0, 2 => y | 2, 0 => -y
    | 1, 2 => z | 2, 1 => -z
    | _, _ => 0
  by_cases h0 : x = 0 ∧ y = 0 ∧ z = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    have : S = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
    change S.rank ≤ 2
    rw [this, Matrix.rank_zero]; omega
  · have hker : ∃ v : Fin 3 → K, v ≠ 0 ∧ S *ᵥ v = 0 := by
      refine ⟨![z, -y, x], ?_, ?_⟩
      · intro h; apply h0
        exact ⟨by simpa using congrFun h 2, by simpa using congrFun h 1, by simpa using congrFun h 0⟩
      · ext i; fin_cases i <;> simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    obtain ⟨v, hv0, hv⟩ := hker
    have hnull := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
    have hker_pos : 1 ≤ finrank K (LinearMap.ker S.mulVecLin) :=
      Module.finrank_pos_iff.mpr ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
    rw [show finrank K (LinearMap.range S.mulVecLin) = S.rank from rfl,
      Module.finrank_pi, Fintype.card_fin] at hnull
    change S.rank ≤ 2; omega

/-- Helper: a `3`-dim subspace `span {D0 0, D0 1, D0 2} ⊆ Mat_{2×2}(K)` factored through `m`
rank-1 terms `tr(U' i * A') * tr(V' i * B') * c k i` satisfies `3 * q ≤ m`, over ANY field `K`
(including characteristic 2!). -/
theorem reduced_2x2_three_plane_bound {q m : ℕ}
    (D0 : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (hD0_li : LinearIndependent K D0)
    (U' : Fin m → Matrix (Fin q) (Fin 2) K)
    (V' : Fin m → Matrix (Fin 2) (Fin q) K)
    (c : Fin 3 → Fin m → K)
    (hcorr : ∀ (k : Fin 3) (A' : Matrix (Fin 2) (Fin q) K) (B' : Matrix (Fin q) (Fin 2) K),
      (D0 k * (A' * B')).trace =
        ∑ i : Fin m, (U' i * A').trace * (V' i * B').trace * c k i) :
    3 * q ≤ m := by
  classical
  -- Find a nonzero `N ∈ Mat_{2×2}(K)` with `tr(N * D0 k) = 0` for all `k : Fin 3`.
  let evD : Matrix (Fin 2) (Fin 2) K →ₗ[K] (Fin 3 → K) := {
    toFun := fun N k => (N * D0 k).trace
    map_add' := fun _ _ => by ext k; simp [Matrix.add_mul, Matrix.trace_add]
    map_smul' := fun _ _ => by ext k; simp [Matrix.smul_mul, Matrix.trace_smul]
  }
  have hker_pos : 0 < finrank K (LinearMap.ker evD) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker evD
    have hrng : finrank K (LinearMap.range evD) ≤ 3 :=
      (Submodule.finrank_le _).trans (by simp [Module.finrank_pi])
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hnull
    omega
  obtain ⟨N, hN_ker, hN_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker evD)
    (fun h => by rw [h, finrank_bot] at hker_pos; omega)
  have hN_tr : ∀ k : Fin 3, (N * D0 k).trace = 0 := fun k => congrFun hN_ker k
  -- Re-express any `M` with `tr(N * M) = 0` as a linear combination of `D0 0, D0 1, D0 2`!
  let AnnN : Submodule K (Matrix (Fin 2) (Fin 2) K) := {
    carrier := {M | (N * M).trace = 0}
    add_mem' := fun h₁ h₂ => by show (N * _).trace = 0; rw [Matrix.mul_add, Matrix.trace_add, h₁, h₂, add_zero]
    zero_mem' := by show (N * 0).trace = 0; simp
    smul_mem' := fun c M h => by show (N * _).trace = 0; rw [Matrix.mul_smul, Matrix.trace_smul, h, smul_zero]
  }
  have hAnn_dim : finrank K AnnN = 3 := by
    let φN : Matrix (Fin 2) (Fin 2) K →ₗ[K] K := {
      toFun := fun M => (N * M).trace
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun _ _ => by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl
    }
    have hsurj : finrank K (LinearMap.range φN) = 1 := by
      have hne : ∃ a b, N a b ≠ 0 := by
        by_contra h; push Not at h; exact hN_ne0 (by ext a b; exact h a b)
      obtain ⟨a₀, b₀, hab⟩ := hne
      have hval : φN (unitMatrix b₀ a₀) = N a₀ b₀ := by
        simp only [φN, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, unitMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single a₀]
        · rw [Finset.sum_eq_single b₀]; simp; (intro j _ hj; simp [hj]); simp
        · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi]
        · simp
      exact le_antisymm ((Submodule.finrank_le _).trans (by simp [Module.finrank_self]))
        (Module.finrank_pos_iff.mpr ⟨⟨⟨φN (unitMatrix b₀ a₀), _, rfl⟩, 0,
          fun h => (hval ▸ hab) (congrArg Subtype.val h)⟩⟩)
    have hnull := LinearMap.finrank_range_add_finrank_ker φN
    change finrank K (LinearMap.range φN) + finrank K AnnN = _ at hnull
    rw [hsurj, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hnull
    omega
  have hspan_eq : Submodule.span K (Set.range D0) = AnnN :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr fun _ ⟨k, hk⟩ => hk ▸ hN_tr k)
      (by rw [finrank_span_eq_card hD0_li, Fintype.card_fin, hAnn_dim])
  -- Helper: any `M` with `tr(N * M) = 0` admits `d : Fin m → K` with `tr(M * (A' * B')) = ∑ i, ... * d i`!
  have hex_form : ∀ M : Matrix (Fin 2) (Fin 2) K, (N * M).trace = 0 →
      ∃ d : Fin m → K, ∀ (A' : Matrix (Fin 2) (Fin q) K) (B' : Matrix (Fin q) (Fin 2) K),
        (M * (A' * B')).trace = ∑ i : Fin m, (U' i * A').trace * (V' i * B').trace * d i := by
    intro M hM
    have hmem : M ∈ Submodule.span K (Set.range D0) := hspan_eq.symm ▸ hM
    refine Submodule.span_induction (p := fun M _ =>
      ∃ d : Fin m → K, ∀ (A' : Matrix (Fin 2) (Fin q) K) (B' : Matrix (Fin q) (Fin 2) K),
        (M * (A' * B')).trace = ∑ i : Fin m, (U' i * A').trace * (V' i * B').trace * d i) ?_
      ⟨0, fun _ _ => by simp⟩
      (fun M₁ M₂ _ _ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ => ⟨d₁ + d₂, fun A' B' => by
        rw [Matrix.add_mul, Matrix.trace_add, hd₁, hd₂, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring⟩)
      (fun t M₁ _ ⟨d₁, hd₁⟩ => ⟨t • d₁, fun A' B' => by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hd₁, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp; ring⟩) hmem
    rintro _ ⟨k, rfl⟩; exact ⟨c k, hcorr k⟩
  -- Split on `N.rank = 1` vs `N.rank = 2`!
  have hN_rk_pos : 1 ≤ N.rank := by
    by_contra h0
    have : N.rank = 0 := by omega
    rw [Matrix.rank_eq_finrank_span_cols] at this
    have hbot := Submodule.finrank_eq_zero.mp this
    exact hN_ne0 (by
      ext a b
      have hm : N.col b ∈ Submodule.span K (Set.range N.col) := Submodule.subset_span ⟨b, rfl⟩
      rw [hbot] at hm; exact congrFun hm a)
  have hN_rk_le2 : N.rank ≤ 2 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (Submodule.finrank_le _).trans (by simp [Module.finrank_pi])
  by_cases hN_rk2 : N.rank = 2
  · -- Subcase 3b (`N` invertible): change coords `A' ↦ N * A''` (so `N` becomes `I₂`!)!
    have hN_det : IsUnit N.det := by
      rw [isUnit_iff_ne_zero]; intro hd
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      have hnull := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
      have hkp : 1 ≤ finrank K (LinearMap.ker N.mulVecLin) :=
        Module.finrank_pos_iff.mpr ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
      rw [show finrank K (LinearMap.range N.mulVecLin) = N.rank from rfl,
        Module.finrank_pi, Fintype.card_fin] at hnull
      omega
    -- Take `M₀ = (E₀₀ - E₁₁) * N`, `M₁ = E₀₁ * N`, `M₂ = E₁₀ * N`: wait, check `tr(N * (X * N⁻¹)) = tr X`!
    let Ninv : Matrix (Fin 2) (Fin 2) K := N⁻¹
    have hNN : N * Ninv = 1 := Matrix.mul_nonsing_inv N hN_det
    have hinvN : Ninv * N = 1 := Matrix.nonsing_inv_mul N hN_det
    let E_D : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    let E_01 : Matrix (Fin 2) (Fin 2) K := unitMatrix 0 1
    let E_10 : Matrix (Fin 2) (Fin 2) K := unitMatrix 1 0
    have htr_D : (N * (E_D * Ninv)).trace = 0 := by
      rw [Matrix.trace_mul_comm N, Matrix.mul_assoc, hinvN, Matrix.mul_one]
      simp [E_D, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have htr_01 : (N * (E_01 * Ninv)).trace = 0 := by
      rw [Matrix.trace_mul_comm N, Matrix.mul_assoc, hinvN, Matrix.mul_one, Matrix.trace_fin_two]
      simp [E_01, unitMatrix, Matrix.of_apply]
    have htr_10 : (N * (E_10 * Ninv)).trace = 0 := by
      rw [Matrix.trace_mul_comm N, Matrix.mul_assoc, hinvN, Matrix.mul_one, Matrix.trace_fin_two]
      simp [E_10, unitMatrix, Matrix.of_apply]
    obtain ⟨d0, hd0⟩ := hex_form (E_D * Ninv) htr_D
    obtain ⟨d1, hd1⟩ := hex_form (E_01 * Ninv) htr_01
    obtain ⟨d2, hd2⟩ := hex_form (E_10 * Ninv) htr_10
    -- Define `uVec i (r, c) := (U' i * N) c r` and `vVec i (r, c) := V' i r c`!
    let uVec (i : Fin m) : Fin 2 × Fin q → K := fun ⟨r, c⟩ => (U' i) c r
    let vVec (i : Fin m) : Fin 2 × Fin q → K := fun ⟨r, c⟩ => (Ninv * V' i) r c
    -- Check `tr((E * Ninv) * (N * A'' * B')) = tr(E * (A'' * B'))`:
    -- Wait: put `A' = N * A''`! Then `(E * Ninv) * (N * A'' * B')` has `Ninv * N = 1`!
    let uVec' (i : Fin m) : Fin 2 × Fin q → K := fun ⟨r, c⟩ => (U' i * N) c r
    let vVec' (i : Fin m) : Fin 2 × Fin q → K := fun ⟨r, c⟩ => V' i r c
    have hpair : ∀ (E : Matrix (Fin 2) (Fin 2) K) (d : Fin m → K),
        (∀ (A' : Matrix (Fin 2) (Fin q) K) (B' : Matrix (Fin q) (Fin 2) K), ((E * Ninv) * (A' * B')).trace =
          ∑ i : Fin m, (U' i * A').trace * (V' i * B').trace * d i) →
        ∀ (x y : Fin 2 × Fin q),
          (E * (unitMatrix x.1 x.2 * unitMatrix y.2 y.1)).trace =
            ∑ i : Fin m, uVec' i x * vVec' i y * d i := by
      intro E d hd ⟨r, c⟩ ⟨r', c'⟩
      have h := hd (N * unitMatrix r c) (unitMatrix c' r')
      have hl : ((E * Ninv) * (N * unitMatrix r c * unitMatrix c' r')).trace =
          (E * (unitMatrix r c * unitMatrix c' r')).trace := by
        calc ((E * Ninv) * (N * unitMatrix r c * unitMatrix c' r')).trace
            = (E * (Ninv * N) * (unitMatrix r c * unitMatrix c' r')).trace := by
              simp only [Matrix.mul_assoc]
          _ = (E * (unitMatrix r c * unitMatrix c' r')).trace := by rw [hinvN, Matrix.mul_one]
      rw [hl] at h; rw [h]
      refine Finset.sum_congr rfl fun i _ => ?_
      have htu : (U' i * (N * unitMatrix r c)).trace = (U' i * N) c r := by
        rw [← Matrix.mul_assoc]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Matrix.of_apply,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single r]; simp; (intro j _ hj; simp [hj]); simp
        · intro x _ hx; apply Finset.sum_eq_zero; intro j _; simp [hx]
        · simp
      have htv : (V' i * unitMatrix c' r').trace = V' i r' c' := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Matrix.of_apply,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single r']
        · rw [Finset.sum_eq_single c']; simp; (intro j _ hj; simp [hj]); simp
        · intro x _ hx; apply Finset.sum_eq_zero; intro j _; simp [hx]
        · simp
      rw [htu, htv]
    -- Apply `block6q_rank_eq` and `skew3_rank_le_two`!
    let D : Matrix (Fin 2 × Fin q) (Fin 2 × Fin q) K :=
      Matrix.of fun ⟨r, c⟩ ⟨r', c'⟩ => if r = r' ∧ c = c' then (if r = 0 then 1 else -1) else 0
    let B1 : Matrix (Fin 2 × Fin q) (Fin 2 × Fin q) K :=
      Matrix.of fun ⟨r, c⟩ ⟨r', c'⟩ => if r = 0 ∧ r' = 1 ∧ c = c' then 1 else 0
    let B2 : Matrix (Fin 2 × Fin q) (Fin 2 × Fin q) K :=
      Matrix.of fun ⟨r, c⟩ ⟨r', c'⟩ => if r = 1 ∧ r' = 0 ∧ c = c' then 1 else 0
    let M : Matrix (Fin 3 × (Fin 2 × Fin q)) (Fin 3 × (Fin 2 × Fin q)) K :=
      Matrix.of fun ⟨α, x⟩ ⟨β, y⟩ =>
        match α, β with
        | 0, 1 => D x y | 1, 0 => -D x y
        | 0, 2 => B1 x y | 2, 0 => -B1 x y
        | 1, 2 => B2 x y | 2, 1 => -B2 x y
        | _, _ => 0
    let S (i : Fin m) : Matrix (Fin 3) (Fin 3) K := Matrix.of fun α β =>
      match α, β with
      | 0, 1 => d0 i | 1, 0 => -d0 i
      | 0, 2 => d2 i | 2, 0 => -d2 i
      | 1, 2 => d1 i | 2, 1 => -d1 i
      | _, _ => 0
    let Mi (i : Fin m) : Matrix (Fin 3 × (Fin 2 × Fin q)) (Fin 3 × (Fin 2 × Fin q)) K :=
      Matrix.of fun ⟨α, x⟩ ⟨β, y⟩ => S i α β * uVec' i x * vVec' i y
    have hD_eq : ∀ x y, D x y = ∑ i : Fin m, uVec' i x * vVec' i y * d0 i := fun x y => by
      rw [← hpair E_D d0 hd0 x y]
      rcases x with ⟨r, c⟩; rcases y with ⟨r', c'⟩
      fin_cases r <;> fin_cases r' <;>
        simp [D, E_D, Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Fin.sum_univ_two,
          ite_mul, mul_ite] <;>
        by_cases hc : c = c' <;> simp [hc, eq_comm]
    have hB1_eq : ∀ x y, B1 x y = ∑ i : Fin m, uVec' i x * vVec' i y * d2 i := fun x y => by
      rw [← hpair E_10 d2 hd2 x y]
      rcases x with ⟨r, c⟩; rcases y with ⟨r', c'⟩
      fin_cases r <;> fin_cases r' <;>
        simp [B1, E_10, Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Fin.sum_univ_two,
          ite_mul, mul_ite] <;>
        by_cases hc : c = c' <;> simp [hc, eq_comm]
    have hB2_eq : ∀ x y, B2 x y = ∑ i : Fin m, uVec' i x * vVec' i y * d1 i := fun x y => by
      rw [← hpair E_01 d1 hd1 x y]
      rcases x with ⟨r, c⟩; rcases y with ⟨r', c'⟩
      fin_cases r <;> fin_cases r' <;>
        simp [B2, E_01, Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Fin.sum_univ_two,
          ite_mul, mul_ite] <;>
        by_cases hc : c = c' <;> simp [hc, eq_comm]
    have hM_sum : M = ∑ i : Fin m, Mi i := by
      ext ⟨α, x⟩ ⟨β, y⟩
      simp only [M, Mi, S, Matrix.of_apply, Matrix.sum_apply]
      fin_cases α <;> fin_cases β <;>
        simp [hD_eq, hB1_eq, hB2_eq, Finset.sum_neg_distrib] <;>
        exact Finset.sum_congr rfl fun i _ => by ring
    have hMi_le : ∀ i : Fin m, (Mi i).rank ≤ 2 := fun i => by
      have h1 : (Mi i).rank ≤ (S i).rank := by
        rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
        let φ : (Fin 3 → K) →ₗ[K] (Fin 3 × (Fin 2 × Fin q) → K) := {
          toFun := fun w ⟨α, x⟩ => w α * uVec' i x
          map_add' := fun w₁ w₂ => funext fun ⟨α, x⟩ => by
            simp only [Pi.add_apply]; ring
          map_smul' := fun _ _ => by ext ⟨α, x⟩; simp [smul_eq_mul]; ring
        }
        have hsub : Submodule.span K (Set.range (Mi i).col) ≤
            (Submodule.span K (Set.range (S i).col)).map φ := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨⟨β, y⟩, rfl⟩
          refine ⟨vVec' i y • (S i).col β, Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩), ?_⟩
          ext ⟨α, x⟩
          simp [φ, Mi, Matrix.col_apply, smul_eq_mul]; ring
        exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
      exact h1.trans (skew3_rank_le_two (d0 i) (d2 i) (d1 i))
    have hrank_add : ∀ (T : Finset (Fin m)),
        (∑ i ∈ T, Mi i).rank ≤ ∑ i ∈ T, (Mi i).rank := fun T => by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hadd : (Mi a + ∑ x ∈ T, Mi x).rank ≤ (Mi a).rank + (∑ x ∈ T, Mi x).rank := by
          let A := Mi a; let B := ∑ x ∈ T, Mi x
          have hle : LinearMap.range (A + B).mulVecLin ≤
              LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
            rintro _ ⟨v, rfl⟩
            change (A + B) *ᵥ v ∈ _
            rw [Matrix.add_mulVec]
            exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩)
              (Submodule.mem_sup_right ⟨v, rfl⟩)
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq
            (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
          have h1 := Submodule.finrank_mono hle
          change finrank K (LinearMap.range (A + B).mulVecLin) ≤
            finrank K (LinearMap.range A.mulVecLin) + finrank K (LinearMap.range B.mulVecLin)
          omega
        exact hadd.trans (Nat.add_le_add_left ih _)
    have h6q : 6 * q ≤ 2 * m := calc
      6 * q = M.rank := (block6q_rank_eq (K := K) q).symm
      _ = (∑ i : Fin m, Mi i).rank := by rw [hM_sum]
      _ ≤ ∑ i : Fin m, (Mi i).rank := hrank_add Finset.univ
      _ ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum fun i _ => hMi_le i
      _ = 2 * m := by simp [mul_comm]
    omega
  · -- Subcase 3a (`N.rank = 1`): factor `N = w * vᵀ`, change basis so `N = E₁₁`, eliminate `q` terms!
    have hN_rk1 : N.rank = 1 := by omega
    -- Pick a nonzero column `w` and row functional `v` so `N a b = w a * v b`!
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin 2, N.col b₀ ≠ 0 := by
      by_contra h; push Not at h; exact hN_ne0 (by ext a b; exact congrFun (h b) a)
    let w : Fin 2 → K := N.col b₀
    have hw_span : Submodule.span K (Set.range N.col) = Submodule.span K {w} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span (s := Set.range N.col) ⟨b₀, rfl⟩)))
        (by rw [← Matrix.rank_eq_finrank_span_cols, hN_rk1, finrank_span_singleton hb₀])).symm
    have hcol_mult : ∀ b : Fin 2, ∃ s : K, N.col b = s • w := fun b => by
      have hm : N.col b ∈ Submodule.span K {w} := hw_span ▸ Submodule.subset_span (s := Set.range N.col) ⟨b, rfl⟩
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hm
      exact ⟨s, hs.symm⟩
    choose v hv using hcol_mult
    have hv_ne0 : v ≠ 0 := fun h0 => hb₀ (by rw [hv b₀, h0]; simp)
    have hN_fac : ∀ a b, N a b = w a * v b := fun a b => by
      have := congrFun (hv b) a; simpa [Matrix.col_apply, smul_eq_mul, mul_comm] using this
    -- Pick invertible `P, Q ∈ GL₂(K)` with `Q * w = e₁` and `vᵀ * P = e₁ᵀ`!
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin 2, w a₀ ≠ 0 := by
      by_contra h; push Not at h; exact hb₀ (funext h)
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin 2, v c₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv_ne0 (funext h)
    let a₁ : Fin 2 := 1 - a₀
    let c₁ : Fin 2 := 1 - c₀
    have ha_ne : a₀ ≠ a₁ := by fin_cases a₀ <;> decide
    have hc_ne : c₀ ≠ c₁ := by fin_cases c₀ <;> decide
    -- `Q` sends `w ↦ e₁`: row 0 kills `w`, row 1 evaluates at `a₀`!
    let Q : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j =>
      if i = 0 then (if j = a₀ then -w a₁ else if j = a₁ then w a₀ else 0)
      else (if j = a₀ then (w a₀)⁻¹ else 0)
    have hQ_det : IsUnit Q.det := by
      rw [isUnit_iff_ne_zero]
      fin_cases a₀
      · simp_all [Q, a₁, Matrix.det_fin_two]
      · simp_all [Q, a₁, Matrix.det_fin_two]
    -- `P` satisfies `(vᵀ * P) = e₁ᵀ`: col 0 kills `v`, col 1 evaluates at `c₀`!
    let P : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j =>
      if j = 0 then (if i = c₀ then -v c₁ else if i = c₁ then v c₀ else 0)
      else (if i = c₀ then (v c₀)⁻¹ else 0)
    have hP_det : IsUnit P.det := by
      rw [isUnit_iff_ne_zero]
      fin_cases c₀
      · simp_all [P, c₁, Matrix.det_fin_two]
      · simp_all [P, c₁, Matrix.det_fin_two]
    -- Then `Pᵀ * Nᵀ * Qᵀ`... check `tr(N * (P * E * Q)) = tr((Q * N * P) * E)`!
    have hQNP : Q * N * P = unitMatrix 1 1 := by
      ext i j
      have hQw : ∀ i', ∑ a, Q i' a * w a = if i' = 1 then 1 else 0 := fun i' => by
        fin_cases a₀ <;> fin_cases i' <;> simp_all [Q, a₁, Fin.sum_univ_two] <;> ring
      have hvP : ∀ j', ∑ b, v b * P b j' = if j' = 1 then 1 else 0 := fun j' => by
        fin_cases c₀ <;> fin_cases j' <;> simp_all [P, c₁, Fin.sum_univ_two] <;> ring
      calc (Q * N * P) i j
          = ∑ b, (∑ a, Q i a * (w a * v b)) * P b j := by
              simp [Matrix.mul_apply, hN_fac]
        _ = (∑ a, Q i a * w a) * (∑ b, v b * P b j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              have hinner : ∑ a, Q i a * (w a * v b) = (∑ a, Q i a * w a) * v b := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
              rw [hinner]; ring
        _ = (if i = 1 then 1 else 0) * (if j = 1 then 1 else 0) := by rw [hQw, hvP]
        _ = unitMatrix 1 1 i j := by fin_cases i <;> fin_cases j <;> simp [unitMatrix]
    have htr_E : ∀ E : Matrix (Fin 2) (Fin 2) K, E 1 1 = 0 → (N * (P * E * Q)).trace = 0 := by
      intro E hE
      have hcomm : (N * (P * E * Q)).trace = ((Q * N * P) * E).trace := by
        rw [show N * (P * E * Q) = (N * P * E) * Q by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm _ Q]
        simp only [Matrix.mul_assoc]
      rw [hcomm, hQNP]
      simp [unitMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hE]
    obtain ⟨d0, hd0⟩ := hex_form (P * unitMatrix 0 0 * Q) (htr_E _ (by simp [unitMatrix]))
    obtain ⟨d1, hd1⟩ := hex_form (P * unitMatrix 0 1 * Q) (htr_E _ (by simp [unitMatrix]))
    obtain ⟨d2, hd2⟩ := hex_form (P * unitMatrix 1 0 * Q) (htr_E _ (by simp [unitMatrix]))
    -- Change basis on `A', B'`: `A' = Q⁻¹ * A''`, `B' = B'' * P⁻¹`, so `tr((P*E*Q)*(A'*B')) = tr(E*(A''*B''))`!
    let Qinv := Q⁻¹
    let Pinv := P⁻¹
    have hQQ : Q * Qinv = 1 := Matrix.mul_nonsing_inv Q hQ_det
    have hPP : Pinv * P = 1 := Matrix.nonsing_inv_mul P hP_det
    let U'' (i : Fin m) : Matrix (Fin q) (Fin 2) K := U' i * Qinv
    let V'' (i : Fin m) : Matrix (Fin 2) (Fin q) K := Pinv * V' i
    have hform : ∀ (E : Matrix (Fin 2) (Fin 2) K) (d : Fin m → K),
        (∀ (A' : Matrix (Fin 2) (Fin q) K) (B' : Matrix (Fin q) (Fin 2) K), ((P * E * Q) * (A' * B')).trace =
          ∑ i : Fin m, (U' i * A').trace * (V' i * B').trace * d i) →
        ∀ (A'' : Matrix (Fin 2) (Fin q) K) (B'' : Matrix (Fin q) (Fin 2) K),
          (E * (A'' * B'')).trace =
            ∑ i : Fin m, (U'' i * A'').trace * (V'' i * B'').trace * d i := by
      intro E d hd A'' B''
      have h := hd (Qinv * A'') (B'' * Pinv)
      have hl : ((P * E * Q) * ((Qinv * A'') * (B'' * Pinv))).trace = (E * (A'' * B'')).trace := by
        calc ((P * E * Q) * ((Qinv * A'') * (B'' * Pinv))).trace
            = (P * (E * (Q * Qinv) * (A'' * B'')) * Pinv).trace := by simp only [Matrix.mul_assoc]
          _ = (Pinv * (P * (E * (A'' * B'')))).trace := by
              rw [hQQ, Matrix.mul_one, Matrix.trace_mul_comm]
          _ = (E * (A'' * B'')).trace := by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
      rw [hl] at h; rw [h]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; congr 1
      · simp [U'', Matrix.mul_assoc]
      · rw [Matrix.trace_mul_comm (V' i) (B'' * Pinv), Matrix.mul_assoc,
          Matrix.trace_mul_comm B'' (Pinv * V' i)]
    have hf00 := hform (unitMatrix 0 0) d0 hd0
    have hf01 := hform (unitMatrix 0 1) d1 hd1
    have hf10 := hform (unitMatrix 1 0) d2 hd2
    -- From `hf01`: `∑ i, (U'' i · 1) * (V'' i 0 ·) * d1 i` represents `a₁ ⬝ᵥ b₀`,
    -- so `{col 1 of U'' i | i : Fin m}` spans `K^q`!
    let u1 (i : Fin m) : Fin q → K := fun c => U'' i c 1
    let u0 (i : Fin m) : Fin q → K := fun c => U'' i c 0
    have hsp_u1 : Submodule.span K (Set.range u1) = ⊤ := by
      by_contra hnt
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin q → K, v₀ ∉ Submodule.span K (Set.range u1) := by
        by_contra h; push Not at h; exact hnt (eq_top_iff.mpr fun x _ => h x)
      obtain ⟨φ, hφ_ker, hφ_ne⟩ := exists_linearForm_sep _ v₀ hv₀
      let a₁ : Fin q → K := fun c => φ (Pi.single c 1)
      have ha₁_orth : ∀ i : Fin m, ∑ c, u1 i c * a₁ c = 0 := fun i => by
        have h0 := hφ_ker (u1 i) (Submodule.subset_span ⟨i, rfl⟩)
        have hexp : u1 i = ∑ c : Fin q, u1 i c • Pi.single c (1 : K) := by
          ext c; simp [Finset.sum_apply, Pi.single_apply]
        rw [hexp, map_sum] at h0
        simpa [a₁, map_smul, smul_eq_mul] using h0
      have ha₁_ne0 : ∃ c₀, a₁ c₀ ≠ 0 := by
        by_contra h; push Not at h; apply hφ_ne
        have hexp : v₀ = ∑ c : Fin q, v₀ c • Pi.single c (1 : K) := by
          ext c; simp [Finset.sum_apply, Pi.single_apply]
        rw [hexp, map_sum]; exact Finset.sum_eq_zero fun c _ => by
          rw [map_smul, show φ (Pi.single c 1) = a₁ c from rfl, h c, smul_zero]
      obtain ⟨c₀, hc₀⟩ := ha₁_ne0
      let A'' : Matrix (Fin 2) (Fin q) K := Matrix.of fun r c => if r = 1 then a₁ c else 0
      let B'' : Matrix (Fin q) (Fin 2) K := unitMatrix c₀ 0
      have h := hf01 A'' B''
      have hl : (unitMatrix 0 1 * (A'' * B'')).trace = a₁ c₀ := by
        simp [unitMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply, A'', B'', Fin.sum_univ_two,
          ite_mul, mul_ite, Finset.sum_eq_single c₀]
      have hr : ∑ i : Fin m, (U'' i * A'').trace * (V'' i * B'').trace * d1 i = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have htu : (U'' i * A'').trace = ∑ c, u1 i c * a₁ c := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, A'', u1, Fin.sum_univ_two]
          rw [htu, ha₁_orth i, zero_mul, zero_mul]
      exact hc₀ (by rw [← hl, h, hr])
    -- Pick `S ⊆ Fin m` of size `q` such that `{u1 i | i ∈ S}` is a basis of `K^q`!
    obtain ⟨Bset, hB_sub, hB_sp, hB_li⟩ := exists_linearIndependent K (Set.range u1)
    rw [hsp_u1] at hB_sp
    have hB_fin : Bset.Finite := (Set.finite_range u1).subset hB_sub
    let _ : Fintype Bset := hB_fin.fintype
    have hB_card : Fintype.card Bset = q := by
      have := finrank_span_eq_card hB_li
      rw [Subtype.range_coe, hB_sp, finrank_top, Module.finrank_pi, Fintype.card_fin] at this
      exact this.symm
    choose toM htoM using fun x : Bset => hB_sub x.property
    have htoM_inj : Function.Injective toM := fun a b h => Subtype.ext (by rw [← htoM a, ← htoM b, h])
    let S : Finset (Fin m) := Finset.univ.image toM
    have hS_card : S.card = q := by
      rw [Finset.card_image_of_injective _ htoM_inj, Finset.card_univ, hB_card]
    let eS : Fin q ≃ Bset := (Fintype.equivFinOfCardEq hB_card).symm
    -- Build invertible `M₁ : Fin q × Fin q` with rows `u1 (toM (eS j))`, and `M₀` with rows `u0 (toM (eS j))`!
    let M1 : Matrix (Fin q) (Fin q) K := Matrix.of fun j c => u1 (toM (eS j)) c
    let M0 : Matrix (Fin q) (Fin q) K := Matrix.of fun j c => u0 (toM (eS j)) c
    have hM1_det : IsUnit M1.det := by
      rw [isUnit_iff_ne_zero]; intro hd
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      have hrows : LinearIndependent K M1.row := by
        have h1 : LinearIndependent K (Subtype.val ∘ eS) := hB_li.comp eS eS.injective
        have heq : (Subtype.val ∘ eS) = M1.row :=
          funext fun j => (htoM (eS j)).symm
        rw [← heq]; exact h1
      -- `det M1ᵀ = det M1 = 0` gives linear dependence of rows of `M1`!
      have hdt : M1ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hd
      obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdt
      exact hw0 (funext (Fintype.linearIndependent_iff.mp hrows w (by
        ext c; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hw c)))
    let Lmat : Matrix (Fin q) (Fin q) K := -(M1⁻¹ * M0)
    -- Remaining indices `Rem = univ \ S` have card `m - q`; show `2 * q ≤ Rem.card`!
    let Rem : Finset (Fin m) := Finset.univ \ S
    have hRem_card : Rem.card + q = m := by
      have hcard_sd : (Finset.univ \ S).card = m - S.card := by
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_sdiff_of_subset (Finset.subset_univ S)
      have hq_le : q ≤ m := by
        rw [← hS_card]
        exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
      change (Finset.univ \ S).card + q = m
      rw [hcard_sd, hS_card]; omega
    -- Define `ψ : Matrix (Fin q) (Fin 2) K →ₗ[K] (Rem → K)` sending `B'' ↦ (i ↦ tr(V'' i * B''))`!
    let ψ : Matrix (Fin q) (Fin 2) K →ₗ[K] (Rem → K) := {
      toFun := fun B'' i => (V'' i.val * B'').trace
      map_add' := fun _ _ => by ext i; rw [Matrix.mul_add, Matrix.trace_add]; rfl
      map_smul' := fun _ _ => by ext i; rw [Matrix.mul_smul, Matrix.trace_smul]; rfl
    }
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro B'' hB''
      have hkill_Rem : ∀ i ∈ Rem, (V'' i * B'').trace = 0 := fun i hi =>
        congrFun hB'' ⟨i, hi⟩
      -- For every `a₀ : Fin q`, set `A'' = [a₀; Lmat *ᵥ a₀]`!
      -- All terms `i ∈ S` have `tr(U'' i * A'') = 0`, and all `i ∈ Rem` have `tr(V'' i * B'') = 0`!
      have hrow_eq : ∀ (a₀ : Fin q → K),
          let A'' : Matrix (Fin 2) (Fin q) K :=
            Matrix.of fun r c => if r = 0 then a₀ c else (Lmat *ᵥ a₀) c
          (unitMatrix 0 0 * (A'' * B'')).trace = 0 ∧ (unitMatrix 1 0 * (A'' * B'')).trace = 0 := by
        intro a₀ A''
        have hU_kill : ∀ i ∈ S, (U'' i * A'').trace = 0 := by
          intro i hi
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
          let j := eS.symm x
          have hxj : eS j = x := eS.apply_symm_apply x
          have hsum : (U'' (toM x) * A'').trace = (M0 *ᵥ a₀ + M1 *ᵥ (Lmat *ᵥ a₀)) j := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, A'', M0, M1, u0, u1, hxj,
              Fin.sum_univ_two, Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.of_apply,
              mul_ite, ↓reduceIte,
              show (1 : Fin 2) ≠ 0 by decide, Finset.sum_add_distrib]
          rw [hsum, show M1 *ᵥ (Lmat *ᵥ a₀) = -(M0 *ᵥ a₀) by
            rw [Matrix.mulVec_mulVec]; dsimp only [Lmat]
            rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M1 hM1_det,
              Matrix.one_mul, Matrix.neg_mulVec]]
          simp
        have hzero : ∀ (E : Matrix (Fin 2) (Fin 2) K) (d : Fin m → K),
            (∀ (A' : Matrix (Fin 2) (Fin q) K) (B' : Matrix (Fin q) (Fin 2) K), (E * (A' * B')).trace =
              ∑ i : Fin m, (U'' i * A').trace * (V'' i * B').trace * d i) →
            (E * (A'' * B'')).trace = 0 := fun E d hd => by
          rw [hd A'' B'']
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i ∈ S
          · rw [hU_kill i hi, zero_mul, zero_mul]
          · rw [hkill_Rem i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩), mul_zero, zero_mul]
        exact ⟨hzero _ d0 hf00, hzero _ d2 hf10⟩
      ext c r
      have ⟨h0, h1⟩ := hrow_eq (Pi.single c 1)
      fin_cases r
      · simpa [unitMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
          Pi.single_apply, Finset.sum_eq_single c] using h0
      · simpa [unitMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
          Pi.single_apply, Finset.sum_eq_single c] using h1
    have h2q : 2 * q ≤ Rem.card := by
      have hle := LinearMap.finrank_le_finrank_of_injective hψ_inj
      simpa [Module.finrank_matrix, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe,
        mul_comm] using hle
    omega

/-- **`eq:partial` (Peng–Wu)**: if `G` supports at least `3` independent tests (`δ ≥ 3`) and
`0 < q`, then `3 * q + δ ≤ |G| + 3` (over ANY field `K`, including characteristic 2!). -/
theorem partial_bound {p q s r : ℕ} (hq : 0 < q) (alg : TraceAlg K p q s r) (G : Finset (Fin r))
    (hδ : 3 ≤ finrank K (suppTests alg G)) :
    3 * q + finrank K (suppTests alg G) ≤ G.card + 3 := by
  classical
  let X := suppTests alg G
  let δ := finrank K X
  -- Kill `δ - 3` independent evaluation coordinates on `G`, leaving `G' ⊆ G` of size `|G| - (δ - 3)`
  -- and a `3`-dim test subspace `X' ⊆ suppTests alg G'`!
  have hex_sub : ∃ G' : Finset (Fin r), G' ⊆ G ∧ G'.card + (δ - 3) = G.card ∧
      3 ≤ finrank K (suppTests alg G') := by
    suffices hstep : ∀ d : ℕ, ∀ (H : Finset (Fin r)), H ⊆ G →
        3 + d ≤ finrank K (suppTests alg H) →
        ∃ G' : Finset (Fin r), G' ⊆ H ∧ G'.card + d = H.card ∧
          3 ≤ finrank K (suppTests alg G') by
      obtain ⟨G', h1, h2, h3⟩ := hstep (δ - 3) G (Finset.Subset.refl _) (by
        have h3δ : 3 ≤ δ := hδ; change 3 + (δ - 3) ≤ δ; omega)
      exact ⟨G', h1, h2, h3⟩
    intro d
    induction d with
    | zero => intro H _ hH; exact ⟨H, Finset.Subset.refl _, by omega, hH⟩
    | succ d ih =>
      intro H hHG hH
      obtain ⟨C, hC, hC0⟩ : ∃ C ∈ suppTests alg H, C ≠ 0 := by
        by_contra hall; push Not at hall
        have : suppTests alg H = ⊥ := eq_bot_iff.mpr fun x hx => hall x hx
        rw [this, finrank_bot] at hH; omega
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ ∈ H, (alg.W i₀ * C).trace ≠ 0 := by
        by_contra hall; push Not at hall
        exact hC0 (alg.gamma_injective hq C fun i => by
          by_cases hi : i ∈ H
          · exact hall i hi
          · exact hC i hi)
      let H1 := H.erase i₀
      have hcard : H1.card + 1 = H.card := Finset.card_erase_add_one hi₀.1
      let ev : suppTests alg H →ₗ[K] K := {
        toFun := fun M => (alg.W i₀ * M.val).trace
        map_add' := fun M₁ M₂ => by
          change (alg.W i₀ * (M₁.val + M₂.val)).trace = _; rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c M => by
          change (alg.W i₀ * (c • M.val)).trace = _; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; rfl
      }
      have hdim_ker : finrank K (LinearMap.ker ev) + 1 = finrank K (suppTests alg H) := by
        have hnull := LinearMap.finrank_range_add_finrank_ker ev
        have hrng : finrank K (LinearMap.range ev) = 1 :=
          le_antisymm ((Submodule.finrank_le _).trans (by simp [Module.finrank_self]))
            (Module.finrank_pos_iff.mpr ⟨⟨⟨ev ⟨C, hC⟩, ⟨C, hC⟩, rfl⟩, 0,
              fun h => hi₀.2 (congrArg Subtype.val h)⟩⟩)
        rw [hrng] at hnull; omega
      have hker_eq : (LinearMap.ker ev).map (suppTests alg H).subtype = suppTests alg H1 := by
        ext M; constructor
        · rintro ⟨⟨M, hM⟩, h0, rfl⟩ i hi
          by_cases heq : i = i₀
          · subst heq; exact h0
          · exact hM i (fun h => hi (Finset.mem_erase.mpr ⟨heq, h⟩))
        · intro hM
          exact ⟨⟨M, fun i hi => hM i (fun h => hi (Finset.mem_erase.mp h).2)⟩,
            hM i₀ (Finset.notMem_erase i₀ H), rfl⟩
      have hdim_H1 : 3 + d ≤ finrank K (suppTests alg H1) := by
        rw [← hker_eq, ← (Submodule.equivMapOfInjective (suppTests alg H).subtype
          (suppTests alg H).subtype_injective _).finrank_eq]
        omega
      obtain ⟨G', hG'1, hG'2, hG'3⟩ := ih H1 ((Finset.erase_subset i₀ H).trans hHG) hdim_H1
      exact ⟨G', hG'1.trans (Finset.erase_subset i₀ H), by omega, hG'3⟩
  obtain ⟨G', _, hG'_card, hG'_dim⟩ := hex_sub
  suffices h3q : 3 * q ≤ G'.card by
    have : 3 ≤ δ := hδ; change 3 * q + δ ≤ G.card + 3; omega
  obtain ⟨bG'⟩ : Nonempty (Module.Basis (Fin (finrank K (suppTests alg G'))) K (suppTests alg G')) :=
    ⟨Module.finBasis K (suppTests alg G')⟩
  let C0 : Fin 3 → Matrix (Fin s) (Fin p) K := fun k => (bG' ⟨k.val, by omega⟩).val
  have hC0_supp : ∀ k i, i ∉ G' → (alg.W i * C0 k).trace = 0 :=
    fun k i hi => (bG' ⟨k.val, by omega⟩).property i hi
  have hC0_li : LinearIndependent K C0 :=
    (bG'.linearIndependent.comp (fun k : Fin 3 => ⟨k.val, by omega⟩)
      (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))).map'
      (suppTests alg G').subtype (Submodule.ker_subtype _)
  let Ic : Submodule K (Fin p → K) := Submodule.span K {v | ∃ k a, v = fun j => C0 k a j}
  let Ir : Submodule K (Fin s → K) := Submodule.span K {v | ∃ k j, v = fun a => C0 k a j}
  have hG'_ge_Ic : q * finrank K Ic ≤ G'.card := by
    let ψ : (G' → K) →ₗ[K] Matrix (Fin q) (Fin p) K := {
      toFun := fun x => ∑ i : G', x i • alg.U i.val
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [mul_smul, Finset.smul_sum]
    }
    let emb : (Fin q → Ic) →ₗ[K] Matrix (Fin q) (Fin p) K := {
      toFun := fun g => Matrix.of fun r j => (g r).val j
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
    }
    have hemb_inj : Function.Injective emb := fun g₁ g₂ h => funext fun r => Subtype.ext
      (funext fun j => congrFun (congrFun h r) j)
    have hle : LinearMap.range emb ≤ LinearMap.range ψ := by
      rintro _ ⟨g, rfl⟩
      have hsingle : ∀ (r₀ : Fin q) (v : Fin p → K), v ∈ Ic →
          (Matrix.of fun r j => if r = r₀ then v j else 0) ∈ LinearMap.range ψ := fun r₀ v hv => by
        refine Submodule.span_induction (p := fun v _ =>
          (Matrix.of fun r j => if r = r₀ then v j else 0) ∈ LinearMap.range ψ) ?_
          (by convert Submodule.zero_mem _; ext r j; simp)
          (fun a b _ _ ha hb => by
            convert Submodule.add_mem _ ha hb using 1; ext r j
            simp only [Matrix.of_apply, Matrix.add_apply]; by_cases h : r = r₀ <;> simp [h])
          (fun c a _ ha => by
            convert Submodule.smul_mem _ c ha using 1; ext r j
            simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; by_cases h : r = r₀ <;> simp [h]) hv
        rintro _ ⟨k, a, rfl⟩
        let B : Matrix (Fin q) (Fin s) K := unitMatrix r₀ a
        have hBC := alg.mul_eq_second B (C0 k)
        refine ⟨fun i => (alg.V i.val * B).trace * (alg.W i.val * C0 k).trace, ?_⟩
        change ∑ i : G', _ = _
        rw [Finset.sum_coe_sort G' (fun i => ((alg.V i * B).trace * (alg.W i * C0 k).trace) • alg.U i)]
        rw [Finset.sum_subset (Finset.subset_univ G') (fun i _ hi => by rw [hC0_supp k i hi, mul_zero, zero_smul])]
        rw [← hBC]; ext r j
        simp only [Matrix.mul_apply, B, unitMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul]
        by_cases h : r = r₀ <;> simp [h]
      have hd : emb g = ∑ r₀ : Fin q, Matrix.of fun r j => if r = r₀ then (g r₀).val j else 0 := by
        ext r j; change (g r).val j = (∑ r₀ : Fin q, Matrix.of fun r j => if r = r₀ then (g r₀).val j else 0) r j
        rw [Matrix.sum_apply]; simp [Matrix.of_apply]
      rw [hd]; exact Submodule.sum_mem _ fun r₀ _ => hsingle r₀ (g r₀).val (g r₀).property
    calc q * finrank K Ic = finrank K (Fin q → Ic) := by
            rw [Module.finrank_pi_fintype]; simp [Finset.sum_const, Finset.card_fin]
      _ = finrank K (LinearMap.range emb) := (LinearMap.finrank_range_of_inj hemb_inj).symm
      _ ≤ finrank K (LinearMap.range ψ) := Submodule.finrank_mono hle
      _ ≤ finrank K (G' → K) := LinearMap.finrank_range_le ψ
      _ = G'.card := by rw [Module.finrank_pi, Fintype.card_coe]
  have hG'_ge_Ir : q * finrank K Ir ≤ G'.card := by
    let ψ : (G' → K) →ₗ[K] Matrix (Fin s) (Fin q) K := {
      toFun := fun x => ∑ i : G', x i • alg.V i.val
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [mul_smul, Finset.smul_sum]
    }
    let emb : (Fin q → Ir) →ₗ[K] Matrix (Fin s) (Fin q) K := {
      toFun := fun g => Matrix.of fun a r => (g r).val a
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
    }
    have hemb_inj : Function.Injective emb := fun g₁ g₂ h => funext fun r => Subtype.ext
      (funext fun a => congrFun (congrFun h a) r)
    have hle : LinearMap.range emb ≤ LinearMap.range ψ := by
      rintro _ ⟨g, rfl⟩
      have hsingle : ∀ (r₀ : Fin q) (v : Fin s → K), v ∈ Ir →
          (Matrix.of fun a r => if r = r₀ then v a else 0) ∈ LinearMap.range ψ := fun r₀ v hv => by
        refine Submodule.span_induction (p := fun v _ =>
          (Matrix.of fun a r => if r = r₀ then v a else 0) ∈ LinearMap.range ψ) ?_
          (by convert Submodule.zero_mem _; ext a r; simp)
          (fun a b _ _ ha hb => by
            convert Submodule.add_mem _ ha hb using 1; ext a' r
            simp only [Matrix.of_apply, Matrix.add_apply]; by_cases h : r = r₀ <;> simp [h])
          (fun c a _ ha => by
            convert Submodule.smul_mem _ c ha using 1; ext a' r
            simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; by_cases h : r = r₀ <;> simp [h]) hv
        rintro _ ⟨k, j, rfl⟩
        let A : Matrix (Fin p) (Fin q) K := unitMatrix j r₀
        have hCA := alg.mul_eq_third (C0 k) A
        refine ⟨fun i => (alg.W i.val * C0 k).trace * (alg.U i.val * A).trace, ?_⟩
        change ∑ i : G', _ = _
        rw [Finset.sum_coe_sort G' (fun i => ((alg.W i * C0 k).trace * (alg.U i * A).trace) • alg.V i)]
        rw [Finset.sum_subset (Finset.subset_univ G') (fun i _ hi => by rw [hC0_supp k i hi, zero_mul, zero_smul])]
        rw [← hCA]; ext a r
        simp only [Matrix.mul_apply, A, unitMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
        by_cases h : r = r₀ <;> simp [h]
      have hd : emb g = ∑ r₀ : Fin q, Matrix.of fun a r => if r = r₀ then (g r₀).val a else 0 := by
        ext a r; change (g r).val a = (∑ r₀ : Fin q, Matrix.of fun a r => if r = r₀ then (g r₀).val a else 0) a r
        rw [Matrix.sum_apply]; simp [Matrix.of_apply]
      rw [hd]; exact Submodule.sum_mem _ fun r₀ _ => hsingle r₀ (g r₀).val (g r₀).property
    calc q * finrank K Ir = finrank K (Fin q → Ir) := by
            rw [Module.finrank_pi_fintype]; simp [Finset.sum_const, Finset.card_fin]
      _ = finrank K (LinearMap.range emb) := (LinearMap.finrank_range_of_inj hemb_inj).symm
      _ ≤ finrank K (LinearMap.range ψ) := Submodule.finrank_mono hle
      _ ≤ finrank K (G' → K) := LinearMap.finrank_range_le ψ
      _ = G'.card := by rw [Module.finrank_pi, Fintype.card_coe]
  by_cases hc3 : 3 ≤ finrank K Ic
  · linarith [Nat.mul_le_mul_right q hc3]
  by_cases hr3 : 3 ≤ finrank K Ir
  · linarith [Nat.mul_le_mul_right q hr3]
  -- Build left-inverse `LP` of `bC` (`LP * Pmat = 1`) and right-inverse `RQ` of `bR` (`Qmat * RQ = 1`)!
  let bC := Module.finBasis K Ic
  let bR := Module.finBasis K Ir
  obtain ⟨Ic', hIc'⟩ := Submodule.exists_isCompl Ic
  let eC := Submodule.prodEquivOfIsCompl Ic Ic' hIc'
  let LP : Matrix (Fin (finrank K Ic)) (Fin p) K :=
    Matrix.of fun c' j => bC.repr (eC.symm (Pi.single j 1)).1 c'
  let Pmat : Matrix (Fin p) (Fin (finrank K Ic)) K :=
    Matrix.of fun j c' => (bC c').val j
  have hLP_P : LP * Pmat = 1 := by
    ext c₁ c₂
    have hv : (bC c₂).val = ∑ j : Fin p, (bC c₂).val j • Pi.single j (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hproj : (eC.symm (bC c₂).val).1 = bC c₂ := by
      have : eC.symm (bC c₂).val = (bC c₂, 0) := by apply eC.injective; simp [eC]
      rw [this]
    have hval : ∑ j : Fin p, bC.repr (eC.symm (Pi.single j 1)).1 c₁ * (bC c₂).val j =
        bC.repr (eC.symm (bC c₂).val).1 c₁ := by
      conv_rhs => rw [hv]
      have hmap : (eC.symm (∑ j : Fin p, (bC c₂).val j • Pi.single j (1 : K))).1 =
          ∑ j : Fin p, (bC c₂).val j • (eC.symm (Pi.single j (1 : K))).1 := by
        rw [map_sum, Prod.fst_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Prod.smul_fst]
      rw [hmap, map_sum, ← Finsupp.lapply_apply (R := K) c₁, map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    simpa [LP, Pmat, Matrix.mul_apply, hproj, Module.Basis.repr_self, Finsupp.single_apply,
      Matrix.one_apply, eq_comm] using hval
  obtain ⟨Ir', hIr'⟩ := Submodule.exists_isCompl Ir
  let eR := Submodule.prodEquivOfIsCompl Ir Ir' hIr'
  let Qmat : Matrix (Fin (finrank K Ir)) (Fin s) K :=
    Matrix.of fun r' a => (bR r').val a
  let RQ : Matrix (Fin s) (Fin (finrank K Ir)) K :=
    Matrix.of fun a r' => bR.repr (eR.symm (Pi.single a 1)).1 r'
  have hQ_RQ : Qmat * RQ = 1 := by
    ext r₁ r₂
    have hv : (bR r₁).val = ∑ a : Fin s, (bR r₁).val a • Pi.single a (1 : K) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    have hproj : (eR.symm (bR r₁).val).1 = bR r₁ := by
      have : eR.symm (bR r₁).val = (bR r₁, 0) := by apply eR.injective; simp [eR]
      rw [this]
    have hval : ∑ a : Fin s, (bR r₁).val a * bR.repr (eR.symm (Pi.single a 1)).1 r₂ =
        bR.repr (eR.symm (bR r₁).val).1 r₂ := by
      conv_rhs => rw [hv]
      have hmap : (eR.symm (∑ a : Fin s, (bR r₁).val a • Pi.single a (1 : K))).1 =
          ∑ a : Fin s, (bR r₁).val a • (eR.symm (Pi.single a (1 : K))).1 := by
        rw [map_sum, Prod.fst_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [map_smul, Prod.smul_fst]
      rw [hmap, map_sum, ← Finsupp.lapply_apply (R := K) r₂, map_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [map_smul, Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul]
    simpa [Qmat, RQ, Matrix.mul_apply, hproj, Module.Basis.repr_self, Finsupp.single_apply,
      Matrix.one_apply] using hval
  have hC0_fac : ∀ k : Fin 3, C0 k = Qmatᵀ * (RQᵀ * C0 k * LPᵀ) * Pmatᵀ := fun k => by
    have h1 : C0 k * LPᵀ * Pmatᵀ = C0 k := by
      ext a j
      have hmem : (fun j' => C0 k a j') ∈ Ic := Submodule.subset_span ⟨k, a, rfl⟩
      have hval : (fun j' => C0 k a j') = ∑ c', bC.repr ⟨_, hmem⟩ c' • (bC c').val := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          (congrArg Subtype.val (bC.sum_repr ⟨fun j' => C0 k a j', hmem⟩)).symm
      have hLP_row : ∀ c', (C0 k * LPᵀ) a c' = bC.repr ⟨_, hmem⟩ c' := fun c' => by
        have hv : (fun j' => C0 k a j') = ∑ j', C0 k a j' • Pi.single j' (1 : K) := by
          ext j'; simp [Finset.sum_apply, Pi.single_apply]
        have hproj : (eC.symm (fun j' => C0 k a j')).1 = ⟨_, hmem⟩ := by
          have : eC.symm (fun j' => C0 k a j') = (⟨_, hmem⟩, 0) :=
            eC.symm_apply_eq.mpr (by change (fun j' => C0 k a j') = (fun j' => C0 k a j') + 0; simp)
          rw [this]
        have hcalc : ∑ j', C0 k a j' * bC.repr (eC.symm (Pi.single j' 1)).1 c' =
            bC.repr (eC.symm (fun j' => C0 k a j')).1 c' := by
          conv_rhs => rw [hv]
          have hmap : (eC.symm (∑ j' : Fin p, C0 k a j' • Pi.single j' (1 : K))).1 =
              ∑ j' : Fin p, C0 k a j' • (eC.symm (Pi.single j' (1 : K))).1 := by
            rw [map_sum, Prod.fst_sum]
            exact Finset.sum_congr rfl fun j' _ => by rw [map_smul, Prod.smul_fst]
          rw [hmap, map_sum, ← Finsupp.lapply_apply (R := K) c', map_sum]
          exact Finset.sum_congr rfl fun j' _ => by
            rw [map_smul, Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul]
        simpa [Matrix.mul_apply, Matrix.transpose_apply, LP, hproj] using hcalc
      have := congrFun hval j
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Pmat, hLP_row, Finset.sum_apply] using this.symm
    have h2 : Qmatᵀ * (RQᵀ * C0 k) = C0 k := by
      ext a j
      have hmem : (fun a' => C0 k a' j) ∈ Ir := Submodule.subset_span ⟨k, j, rfl⟩
      have hval : (fun a' => C0 k a' j) = ∑ r', bR.repr ⟨_, hmem⟩ r' • (bR r').val := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          (congrArg Subtype.val (bR.sum_repr ⟨fun a' => C0 k a' j, hmem⟩)).symm
      have hRQ_col : ∀ r', (RQᵀ * C0 k) r' j = bR.repr ⟨_, hmem⟩ r' := fun r' => by
        have hv : (fun a' => C0 k a' j) = ∑ a', C0 k a' j • Pi.single a' (1 : K) := by
          ext a'; simp [Finset.sum_apply, Pi.single_apply]
        have hproj : (eR.symm (fun a' => C0 k a' j)).1 = ⟨_, hmem⟩ := by
          have : eR.symm (fun a' => C0 k a' j) = (⟨_, hmem⟩, 0) :=
            eR.symm_apply_eq.mpr (by change (fun a' => C0 k a' j) = (fun a' => C0 k a' j) + 0; simp)
          rw [this]
        have hcalc : ∑ a', bR.repr (eR.symm (Pi.single a' 1)).1 r' * C0 k a' j =
            bR.repr (eR.symm (fun a' => C0 k a' j)).1 r' := by
          conv_rhs => rw [hv]
          have hmap : (eR.symm (∑ a' : Fin s, C0 k a' j • Pi.single a' (1 : K))).1 =
              ∑ a' : Fin s, C0 k a' j • (eR.symm (Pi.single a' (1 : K))).1 := by
            rw [map_sum, Prod.fst_sum]
            exact Finset.sum_congr rfl fun a' _ => by rw [map_smul, Prod.smul_fst]
          rw [hmap, map_sum, ← Finsupp.lapply_apply (R := K) r', map_sum]
          exact Finset.sum_congr rfl fun a' _ => by
            rw [map_smul, Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
        simpa [Matrix.mul_apply, Matrix.transpose_apply, RQ, hproj] using hcalc
      have := congrFun hval a
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Qmat, hRQ_col, Finset.sum_apply,
        mul_comm] using this.symm
    calc C0 k = Qmatᵀ * (RQᵀ * C0 k) := h2.symm
      _ = Qmatᵀ * (RQᵀ * (C0 k * LPᵀ * Pmatᵀ)) := by rw [h1]
      _ = Qmatᵀ * (RQᵀ * C0 k * LPᵀ) * Pmatᵀ := by simp only [Matrix.mul_assoc]
  -- Now `dim Ic = dim Ir = 2` since `C0 0, C0 1, C0 2` are linearly independent!
  have hprod_ge : 3 ≤ finrank K Ir * finrank K Ic := by
    let emb : (Fin 3 → K) →ₗ[K] Matrix (Fin (finrank K Ir)) (Fin (finrank K Ic)) K := {
      toFun := fun g => ∑ k : Fin 3, g k • (RQᵀ * C0 k * LPᵀ)
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [mul_smul, Finset.smul_sum]
    }
    have hemb_inj : Function.Injective emb := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro g hg
      have h0 : ∑ k : Fin 3, g k • C0 k = 0 := by
        have := congrArg (fun M => Qmatᵀ * M * Pmatᵀ) hg
        simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_zero, Matrix.zero_mul,
          Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at this
        simpa [← hC0_fac] using this
      exact funext (Fintype.linearIndependent_iff.mp hC0_li g h0)
    have hle := LinearMap.finrank_le_finrank_of_injective hemb_inj
    simpa [Module.finrank_pi, Module.finrank_matrix, Fintype.card_fin] using hle
  have hIc2 : finrank K Ic = 2 := by nlinarith
  have hIr2 : finrank K Ir = 2 := by nlinarith
  -- Transport `LP, Pmat, Qmat, RQ, C0` to `Fin 2` via `finCongr` and call `reduced_2x2_three_plane_bound`!
  let LP2 : Matrix (Fin 2) (Fin p) K := LP.submatrix (finCongr hIc2.symm) id
  let P2 : Matrix (Fin p) (Fin 2) K := Pmat.submatrix id (finCongr hIc2.symm)
  let Q2 : Matrix (Fin 2) (Fin s) K := Qmat.submatrix (finCongr hIr2.symm) id
  let RQ2 : Matrix (Fin s) (Fin 2) K := RQ.submatrix id (finCongr hIr2.symm)
  have hLP2_P2 : LP2 * P2 = 1 := by
    ext i j; simpa [LP2, P2, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hLP_P (finCongr hIc2.symm i)) (finCongr hIc2.symm j)
  have hQ2_RQ2 : Q2 * RQ2 = 1 := by
    ext i j; simpa [Q2, RQ2, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hQ_RQ (finCongr hIr2.symm i)) (finCongr hIr2.symm j)
  let D0 (k : Fin 3) : Matrix (Fin 2) (Fin 2) K := RQ2ᵀ * C0 k * LP2ᵀ
  have hC0_fac2 : ∀ k : Fin 3, C0 k = Q2ᵀ * D0 k * P2ᵀ := fun k => by
    have heq : Q2ᵀ * D0 k * P2ᵀ = Qmatᵀ * (RQᵀ * C0 k * LPᵀ) * Pmatᵀ := by
      have h1 : D0 k = (RQᵀ * C0 k * LPᵀ).submatrix (finCongr hIr2.symm) (finCongr hIc2.symm) := by
        ext r' c'
        simp only [D0, RQ2, LP2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      rw [h1]
      ext a j
      simp only [Q2, P2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      refine Fintype.sum_equiv (finCongr hIc2.symm) _ _ fun c' => ?_
      refine congrArg (· * Pmat j (finCongr hIc2.symm c')) ?_
      exact Fintype.sum_equiv (finCongr hIr2.symm) _ _ fun _ => rfl
    rw [heq, ← hC0_fac k]
  have hD0_li : LinearIndependent K D0 := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 : ∑ k : Fin 3, g k • C0 k = 0 := by
      have := congrArg (fun M => Q2ᵀ * M * P2ᵀ) hg
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul] at this
      simpa [← hC0_fac2] using this
    exact Fintype.linearIndependent_iff.mp hC0_li g h0
  let eG' : Fin G'.card ≃ G' := (Fintype.equivFinOfCardEq (Fintype.card_coe G')).symm
  have hred := reduced_2x2_three_plane_bound D0 hD0_li
    (fun t => alg.U (eG' t).val * LP2ᵀ)
    (fun t => RQ2ᵀ * alg.V (eG' t).val)
    (fun k t => (alg.W (eG' t).val * C0 k).trace)
    (fun k A' B' => by
      have h := alg.correct (LP2ᵀ * A') (B' * RQ2ᵀ) (C0 k)
      have hl : (C0 k * ((LP2ᵀ * A') * (B' * RQ2ᵀ))).trace = (D0 k * (A' * B')).trace := by
        calc (C0 k * ((LP2ᵀ * A') * (B' * RQ2ᵀ))).trace
            = (Q2ᵀ * D0 k * (P2ᵀ * LP2ᵀ) * (A' * B') * RQ2ᵀ).trace := by
              rw [hC0_fac2 k]; simp only [Matrix.mul_assoc]
          _ = (D0 k * (A' * B') * (RQ2ᵀ * Q2ᵀ)).trace := by
              rw [show P2ᵀ * LP2ᵀ = 1 by rw [← Matrix.transpose_mul, hLP2_P2, Matrix.transpose_one],
                Matrix.mul_one, show Q2ᵀ * D0 k * (A' * B') * RQ2ᵀ = Q2ᵀ * (D0 k * (A' * B') * RQ2ᵀ) by
                  simp only [Matrix.mul_assoc], Matrix.trace_mul_comm Q2ᵀ]
              simp only [Matrix.mul_assoc]
          _ = (D0 k * (A' * B')).trace := by
              rw [show RQ2ᵀ * Q2ᵀ = 1 by rw [← Matrix.transpose_mul, hQ2_RQ2, Matrix.transpose_one],
                Matrix.mul_one]
      rw [hl] at h; rw [h]
      have hsub : ∑ i ∈ G', (alg.U i * (LP2ᵀ * A')).trace * (alg.V i * (B' * RQ2ᵀ)).trace *
            (alg.W i * C0 k).trace =
          ∑ i : Fin r, (alg.U i * (LP2ᵀ * A')).trace * (alg.V i * (B' * RQ2ᵀ)).trace *
            (alg.W i * C0 k).trace :=
        Finset.sum_subset (Finset.subset_univ G') fun i _ hi => by rw [hC0_supp k i hi, mul_zero]
      rw [← hsub, ← Finset.sum_coe_sort G', ← Equiv.sum_comp eG']
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1; congr 1
      · simp [Matrix.mul_assoc]
      · rw [Matrix.trace_mul_comm (alg.V _) (B' * RQ2ᵀ), Matrix.mul_assoc,
          Matrix.trace_mul_comm B' (RQ2ᵀ * alg.V _)])
  exact hred

/-! ## 2. `line_no_test`, `plane_at_most_two`, and `column_ruling` for `⟨3, 4, 5⟩`, `r ≤ 38` -/

/-- On a 1-dim column subspace `I ⊆ K³`, `G = {i | colsIn U I i}` supports NO nonzero test! -/
theorem line_no_test {r : ℕ} (nd : NormAlgData K 3 3 5 r) (hr : r ≤ 38)
    (h245 : ∀ r', Nonempty (TraceAlg K 2 4 5 r') → 32 ≤ r')
    (I : Submodule K (Fin 3 → K)) (hI : finrank K I = 1)
    (G : Finset (Fin r)) (hG : ∀ i ∈ G, colsIn nd.alg.U I i) :
    finrank K (suppTests nd.alg G) = 0 := by
  let δ := finrank K (suppTests nd.alg G)
  have hlow := sup_lower_bound nd G
  -- For `dim I = 1`, every row of `C ∈ suppTests G` is a multiple of a single generator `a₀ ∈ I`,
  -- so `δ ≤ finrank (testRowSpan (suppTests G))`!
  have hδ_le_bG : δ ≤ finrank K (testRowSpan (suppTests nd.alg G)) := by
    obtain ⟨a₀, ha₀I, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := I)
      (fun h => by rw [h, finrank_bot] at hI; omega)
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, a₀ k₀ ≠ 0 := by
      by_contra h; push Not at h; exact ha₀0 (funext h)
    have hspI : I = Submodule.span K {a₀} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr fun _ hx => hx ▸ ha₀I)
        (by rw [hI, finrank_span_singleton (fun h => hk₀ (congrFun h k₀))])).symm
    let φ : suppTests nd.alg G →ₗ[K] testRowSpan (suppTests nd.alg G) := {
      toFun := fun C => ⟨fun a => C.val a k₀, Submodule.subset_span ⟨C.val, C.property, k₀, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro C hC
      apply Subtype.ext; ext a k
      have hmem : (fun k' => C.val a k') ∈ I :=
        colIdeal_le_of_colsIn nd G I hG (rows_in_colIdeal_of_supp nd.alg G C.property a)
      rw [hspI, Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have h0 : C.val a k₀ = 0 := congrFun (congrArg Subtype.val hC) a
      have hc0 : c = 0 := by
        have := congrFun hc k₀; rw [h0] at this
        exact (mul_eq_zero.mp this).resolve_right hk₀
      have := congrFun hc k; simp [hc0] at this; exact this.symm
    exact LinearMap.finrank_le_finrank_of_injective hφ_inj
  obtain ⟨r', hr'_le, h245_alg⟩ := sup_upper_bound nd.alg I hI (by decide) G hG
  have h32 := h245 r' h245_alg
  omega

/-- On a 2-dim column subspace `I ⊆ K³`, `G = {i | colsIn U I i}` supports at most `2` tests! -/
theorem plane_at_most_two {r : ℕ} (alg : TraceAlg K 3 4 5 r) (hr : r ≤ 38)
    (I : Submodule K (Fin 3 → K)) (hI : finrank K I = 2)
    (G : Finset (Fin r)) (hG : ∀ i ∈ G, colsIn alg.U I i) :
    finrank K (suppTests alg G) ≤ 2 := by
  by_contra hgt
  have hδ3 : 3 ≤ finrank K (suppTests alg G) := by omega
  have hp := partial_bound (by decide) alg G hδ3
  obtain ⟨r', hr'_le, ⟨h145⟩⟩ := sup_upper_bound alg I hI (by decide) G hG
  have h20 : 20 ≤ r' := h145.one_mul_lb
  omega

/-- **`lem:ruling` (for `H = P`)**: for `0 ≠ y ∈ D`, `G = supp y`, `k = finrank (M * y)`,
there exists `I : Submodule K (Fin p → K)` with `finrank I = k`, `∀ i ∈ G, colsIn U I i`,
and `k ≤ finrank (suppTests nd.alg G)`. -/
theorem column_ruling {p f s r : ℕ} (nd : NormAlgData K p f s r)
    (y : nd.Dsub) (hy0 : y.val ≠ 0) :
    let G : Finset (Fin r) := @Finset.filter (Fin r) (fun i => y.val i ≠ 0) (Classical.decPred _) Finset.univ
    ∃ I : Submodule K (Fin p → K),
      finrank K I = finrank K (prodSub nd.Msub (Submodule.span K {y.val})) ∧
      (∀ i ∈ G, colsIn nd.alg.U I i) ∧
      finrank K I ≤ finrank K (suppTests nd.alg G) := by
  intro G
  have hG_mem : ∀ i : Fin r, i ∈ G ↔ y.val i ≠ 0 := fun i => by
    dsimp only [G]; rw [@Finset.mem_filter]; simp
  let AG : Submodule K (Fin p → K) :=
    Submodule.span K ((G : Set (Fin r)).image fun i => (nd.alg.U i)ᵀ *ᵥ etaVec nd.t)
  -- `v ↦ m(v) * y` maps `K^p` onto `prodSub M (span {y})` with kernel `perp AG`!
  let μ : (Fin p → K) →ₗ[K] (Fin r → K) := {
    toFun := fun v => nd.mVec v * y.val
    map_add' := fun _ _ => by rw [map_add, add_mul]
    map_smul' := fun c v => by ext i; simp [map_smul, mul_assoc]
  }
  have hrng_μ : LinearMap.range μ = prodSub nd.Msub (Submodule.span K {y.val}) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact mul_mem_prodSub ⟨v, rfl⟩ (Submodule.subset_span (Set.mem_singleton _))
    · refine prodSub_le_iff.mpr ?_
      rintro _ ⟨v, rfl⟩ z hz
      rw [Submodule.mem_span_singleton] at hz; obtain ⟨c, rfl⟩ := hz
      exact ⟨c • v, by ext i; simp [μ, map_smul]; ring⟩
  have hker_μ : LinearMap.ker μ = perp AG := by
    ext v; constructor
    · intro hv a ha
      refine Submodule.span_induction (p := fun a _ => a ⬝ᵥ v = 0) ?_ (zero_dotProduct v)
        (fun _ _ _ _ h1 h2 => by rw [add_dotProduct, h1, h2, add_zero])
        (fun c _ _ h1 => by rw [smul_dotProduct, h1, smul_zero]) ha
      rintro _ ⟨i, hi, rfl⟩
      have hyi : y.val i ≠ 0 := (hG_mem i).mp hi
      have h0 : nd.mVec v i * y.val i = 0 := congrFun hv i
      have hm0 : nd.mVec v i = 0 := (mul_eq_zero.mp h0).resolve_right hyi
      have : ((nd.alg.U i)ᵀ *ᵥ etaVec nd.t) ⬝ᵥ v = nd.mVec v i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum,
          NormAlgData.mVec, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rwa [this]
    · intro hv; ext i
      by_cases hi : y.val i = 0
      · simp [μ, hi]
      · have hmem : (nd.alg.U i)ᵀ *ᵥ etaVec nd.t ∈ AG :=
          Submodule.subset_span ⟨i, (hG_mem i).mpr hi, rfl⟩
        have h0 := hv _ hmem
        have : ((nd.alg.U i)ᵀ *ᵥ etaVec nd.t) ⬝ᵥ v = nd.mVec v i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum,
            NormAlgData.mVec, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [this] at h0; simp [μ, h0]
  have hAG_dim : finrank K AG = finrank K (prodSub nd.Msub (Submodule.span K {y.val})) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker μ
    have hp_dim := finrank_add_finrank_perp AG
    rw [hrng_μ, hker_μ, Module.finrank_pi, Fintype.card_fin] at hnull
    omega
  -- `Cy y v ∈ suppTests G` for all `v`, so `I' := span {rows of Cy y v} ≤ colIdeal U G ≤ AG`!
  have hCy_supp : ∀ v : Fin p → K, nd.Cy y v ∈ suppTests nd.alg G := fun v i hi => by
    have hyi : y.val i = 0 := by
      by_contra hne; exact hi ((hG_mem i).mpr hne)
    have h := congrFun (nd.gammaMap_Cy y v) i
    simpa [NormAlgData.gammaMap, hyi] using h
  let I' : Submodule K (Fin p → K) :=
    Submodule.span K {a | ∃ (v : Fin p → K) (r' : Fin s), a = fun k => nd.Cy y v r' k}
  have hI'_le_col : I' ≤ colIdeal nd.alg.U G :=
    Submodule.span_le.mpr fun _ ⟨v, r', ha⟩ => ha ▸ rows_in_colIdeal_of_supp nd.alg G (hCy_supp v) r'
  have hcol_le_AG : colIdeal nd.alg.U G ≤ AG := fun a ha => by
    have h0 := ha (Pi.single 0 1)
    have heq : (Matrix.of fun k j => a k * (Pi.single 0 (1 : K) : Fin (f + 1) → K) j) *ᵥ etaVec nd.t = a := by
      ext k; simp [Matrix.mulVec, dotProduct, etaVec, Pi.single_apply]
    rw [← heq]
    refine Submodule.span_induction (p := fun M _ => M *ᵥ etaVec nd.t ∈ AG) ?_
      (by simp [AG.zero_mem])
      (fun A B _ _ hA hB => by rw [Matrix.add_mulVec]; exact AG.add_mem hA hB)
      (fun c A _ hA => by rw [Matrix.smul_mulVec]; exact AG.smul_mem c hA) h0
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hperp_eq : perp I' = perp AG := by
    apply le_antisymm
    · intro u hu
      rw [← hker_μ]; show nd.mVec u * y.val = 0
      have hCy0 : nd.Cy y u = 0 := by
        ext r' k
        have : (nd.Cy y u *ᵥ (Pi.single k 1)) r' = 0 := by
          have hrc := nd.Cy_recip y u (Pi.single k 1)
          have := congrFun hrc r'
          rw [← this]
          exact hu _ (Submodule.subset_span ⟨Pi.single k 1, r', rfl⟩)
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
      rw [← nd.gammaMap_Cy y u, hCy0, map_zero]
    · intro u hu a ha; exact hu a (hcol_le_AG (hI'_le_col ha))
  have hI'_eq_AG : I' = AG := Submodule.eq_of_le_of_finrank_eq (hI'_le_col.trans hcol_le_AG) (by
    have h1 := finrank_add_finrank_perp I'
    have h2 := finrank_add_finrank_perp AG
    rw [hperp_eq] at h1; omega)
  have hcol_eq_AG : colIdeal nd.alg.U G = AG :=
    le_antisymm hcol_le_AG (hI'_eq_AG ▸ hI'_le_col)
  refine ⟨AG, hAG_dim, fun i hi j => ?_, ?_⟩
  · have hmem : (nd.alg.U i)ᵀ *ᵥ etaVec nd.t ∈ colIdeal nd.alg.U G := by
      rw [hcol_eq_AG]; exact Submodule.subset_span ⟨i, hi, rfl⟩
    have := nd.col_closed G i hi hmem j
    rwa [hcol_eq_AG] at this
  · -- `nd.Cy y : (Fin p → K) →ₗ[K] suppTests nd.alg G` has kernel `perp AG`, so range dim = `finrank AG`!
    let ψ : (Fin p → K) →ₗ[K] suppTests nd.alg G := {
      toFun := fun v => ⟨nd.Cy y v, hCy_supp v⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
    }
    have hker_ψ : LinearMap.ker ψ = perp AG := by
      rw [← hker_μ]; ext v; constructor
      · intro hv; show nd.mVec v * y.val = 0
        have hv' : nd.Cy y v = 0 := congrArg Subtype.val hv
        rw [← nd.gammaMap_Cy y v, hv', map_zero]
      · intro hv; apply Subtype.ext; apply nd.gammaMap_injective
        change nd.gammaMap (nd.Cy y v) = nd.gammaMap 0
        rw [nd.gammaMap_Cy y v, map_zero]; exact hv
    have hnull := LinearMap.finrank_range_add_finrank_ker ψ
    have hp_dim := finrank_add_finrank_perp AG
    have hrng_le := Submodule.finrank_le (LinearMap.range ψ)
    rw [hker_ψ, Module.finrank_pi, Fintype.card_fin] at hnull
    omega

/-! ## 3. Lovitz–Petrov 2-factor theorem and `lem:component` -/

/-- A family of rank-1 matrices `M i = x i ⊗ y i` indexed by `S : Finset ι` is connected if no
nontrivial partition `S = T₁ ∪ T₂` splits `span (M '' S)` as a direct sum. -/
def Rank1Connected {ι : Type*} [DecidableEq ι] {a b : ℕ} (M : ι → Matrix (Fin a) (Fin b) K) (S : Finset ι) : Prop :=
  ∀ T : Finset ι, T ⊆ S → T.Nonempty → (S \ T).Nonempty →
    Submodule.span K (M '' (T : Set ι)) ⊓ Submodule.span K (M '' ((S \ T : Finset ι) : Set ι)) ≠ ⊥

/-- **Lovitz–Petrov (2023) Theorem 6, two-factor case** (self-contained 50-line proof):
if `{x i ⊗ y i | i ∈ S}` is a nonempty connected family of nonzero rank-1 matrices, then
`finrank (span (x '' S)) + finrank (span (y '' S)) ≤ finrank (span (M '' S)) + 1`. -/
theorem connected_rank1_bound {ι : Type*} [DecidableEq ι] {a b : ℕ}
    (x : ι → (Fin a → K)) (y : ι → (Fin b → K)) (S : Finset ι)
    (hS : S.Nonempty)
    (hx0 : ∀ i ∈ S, x i ≠ 0) (hy0 : ∀ i ∈ S, y i ≠ 0)
    (hconn : Rank1Connected (fun i => Matrix.of fun r c => x i r * y i c) S) :
    finrank K (Submodule.span K (x '' (S : Set ι))) +
      finrank K (Submodule.span K (y '' (S : Set ι))) ≤
    finrank K (Submodule.span K ((fun i => Matrix.of fun r c => x i r * y i c) '' (S : Set ι))) + 1 := by
  classical
  let M (i : ι) : Matrix (Fin a) (Fin b) K := Matrix.of fun r c => x i r * y i c
  have hM_ne : ∀ i ∈ S, M i ≠ 0 := fun i hi h0 => by
    obtain ⟨r, hr⟩ : ∃ r, x i r ≠ 0 := by
      by_contra h; push Not at h; exact hx0 i hi (funext h)
    obtain ⟨c, hc⟩ : ∃ c, y i c ≠ 0 := by
      by_contra h; push Not at h; exact hy0 i hi (funext h)
    exact mul_ne_zero hr hc (congrFun (congrFun h0 r) c)
  suffices hstep : ∀ k : ℕ, ∀ T : Finset ι, T ⊆ S → T.Nonempty → (S \ T).card = k →
      finrank K (Submodule.span K (x '' (T : Set ι))) +
        finrank K (Submodule.span K (y '' (T : Set ι))) ≤
      finrank K (Submodule.span K (M '' (T : Set ι))) + 1 →
      finrank K (Submodule.span K (x '' (S : Set ι))) +
        finrank K (Submodule.span K (y '' (S : Set ι))) ≤
      finrank K (Submodule.span K (M '' (S : Set ι))) + 1 by
    obtain ⟨i₀, hi₀⟩ := hS
    refine hstep (S \ {i₀}).card {i₀} (Finset.singleton_subset_iff.mpr hi₀)
      (Finset.singleton_nonempty i₀) rfl ?_
    have hx' := hx0 i₀ hi₀
    have hy' := hy0 i₀ hi₀
    have hM' : (fun i => Matrix.of fun r c => x i r * y i c) i₀ ≠ 0 := hM_ne i₀ hi₀
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, Set.image_singleton,
      finrank_span_singleton hx', finrank_span_singleton hy', finrank_span_singleton hM']
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T hTS hTne hcard hinv
    by_cases hrem : (S \ T).Nonempty
    · -- Pick a minimal nonempty `B ⊆ S \ T` such that `span (M '' T) ⊓ span (M '' B) ≠ ⊥`!
      let P_fin (B : Finset ι) : Prop :=
        B ⊆ S \ T ∧ B.Nonempty ∧
          Submodule.span K (M '' (T : Set ι)) ⊓ Submodule.span K (M '' (B : Set ι)) ≠ ⊥
      have hhex : ∃ n, ∃ B : Finset ι, B.card = n ∧ P_fin B :=
        ⟨(S \ T).card, S \ T, rfl, Finset.Subset.refl _, hrem, hconn T hTS hTne hrem⟩
      obtain ⟨B, hBcard_eq, hBsub, hBne, hBmeet⟩ := Nat.find_spec hhex
      have hBmin : ∀ B' : Finset ι, B'.card < B.card → ¬ P_fin B' := fun B' hlt hP' =>
        Nat.find_min hhex (hBcard_eq ▸ hlt) ⟨B', rfl, hP'⟩
      let V_old := Submodule.span K (M '' (T : Set ι))
      let V_B := Submodule.span K (M '' (B : Set ι))
      let b' := B.card
      have hB_pos : 1 ≤ b' := Finset.Nonempty.card_pos hBne
      -- Pick a nonzero `P ∈ V_old ⊓ V_B` and write `P = ∑ j : B, α j • M j`!
      obtain ⟨P, hP_mem, hP_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBmeet
      have hP_B : P ∈ V_B := hP_mem.2
      have hP_old : P ∈ V_old := hP_mem.1
      have hlin_rep : ∃ α : B → K, P = ∑ j : B, α j • M j.val := by
        have : P ∈ Submodule.span K (Set.range fun j : B => M j.val) := by
          convert hP_B using 2; ext m; simp
        obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp this
        exact ⟨fun j => f j, by simpa [Finsupp.sum_fintype] using hf.symm⟩
      obtain ⟨α, hα_eq⟩ := hlin_rep
      -- Every `α j ≠ 0` by minimality of `B`!
      have hα_ne : ∀ j : B, α j ≠ 0 := by
        intro j hj
        have hP_er : P ∈ Submodule.span K (M '' ((B.erase j.val : Finset ι) : Set ι)) := by
          rw [hα_eq]
          refine Submodule.sum_mem _ fun i _ => ?_
          by_cases heq : i = j
          · subst heq; simp [hj]
          · exact Submodule.smul_mem _ _ (Submodule.subset_span
              ⟨i.val, Finset.mem_erase.mpr ⟨fun h => heq (Subtype.ext h), i.property⟩, rfl⟩)
        have hne_er : (B.erase j.val).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.coe_empty, Set.image_empty, Submodule.span_empty] at hP_er
          exact hP_ne0 hP_er
        exact hBmin (B.erase j.val) (Finset.card_erase_lt_of_mem j.property)
          ⟨(Finset.erase_subset _ _).trans hBsub, hne_er, fun hbot => by
            have hm : P ∈ V_old ⊓ Submodule.span K (M '' ((B.erase j.val : Finset ι) : Set ι)) :=
              ⟨hP_old, hP_er⟩
            rw [hbot] at hm; exact hP_ne0 hm⟩
      -- `M` is linearly independent on `B`!
      have hM_li : LinearIndependent K (fun j : B => M j.val) := by
        rw [Fintype.linearIndependent_iff]; intro β hβ
        by_contra hne; push Not at hne
        obtain ⟨j₀, hj₀⟩ := hne
        let Q := P - (α j₀ / β j₀) • (∑ j : B, β j • M j.val)
        have hQ_eq : Q = P := by
          dsimp only [Q]
          rw [show (∑ j : B, β j • M j.val) = 0 from hβ, smul_zero, sub_zero]
        have hQ_er : Q ∈ Submodule.span K (M '' ((B.erase j₀.val : Finset ι) : Set ι)) := by
          have : Q = ∑ j : B, (α j - (α j₀ / β j₀) * β j) • M j.val := by
            simp only [Q, hα_eq, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, sub_smul]
          rw [this]
          refine Submodule.sum_mem _ fun j _ => ?_
          by_cases heq : j = j₀
          · subst heq; simp [div_mul_cancel₀ _ hj₀]
          · exact Submodule.smul_mem _ _ (Submodule.subset_span
              ⟨j.val, Finset.mem_erase.mpr ⟨fun h => heq (Subtype.ext h), j.property⟩, rfl⟩)
        rw [hQ_eq] at hQ_er
        have hne_er : (B.erase j₀.val).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.coe_empty, Set.image_empty, Submodule.span_empty] at hQ_er
          exact hP_ne0 hQ_er
        exact hBmin (B.erase j₀.val) (Finset.card_erase_lt_of_mem j₀.property)
          ⟨(Finset.erase_subset _ _).trans hBsub, hne_er, fun hbot => by
            have hm : P ∈ V_old ⊓ Submodule.span K (M '' ((B.erase j₀.val : Finset ι) : Set ι)) :=
              ⟨hP_old, hQ_er⟩
            rw [hbot] at hm; exact hP_ne0 hm⟩
      have hVB_dim : finrank K V_B = b' := by
        have heq : M '' (B : Set ι) = Set.range (fun j : B => M j.val) := by ext m; simp
        rw [show V_B = Submodule.span K (Set.range fun j : B => M j.val) from congrArg (Submodule.span K) heq,
          finrank_span_eq_card hM_li, Fintype.card_coe]
      -- `finrank (V_old ⊓ V_B) = 1`!
      have hinf_dim : finrank K ↥(V_old ⊓ V_B) = 1 := by
        have hge1 : 1 ≤ finrank K ↥(V_old ⊓ V_B) :=
          Module.finrank_pos_iff.mpr ⟨⟨⟨P, hP_mem⟩, 0, fun h => hP_ne0 (congrArg Subtype.val h)⟩⟩
        by_contra hne1
        have hge2 : 2 ≤ finrank K ↥(V_old ⊓ V_B) := by omega
        -- Pick `Q ∈ V_old ⊓ V_B` independent of `P` and cancel one coefficient `j₀`!
        have hPQ_li : ∃ R ∈ V_old ⊓ V_B, R ≠ 0 ∧
            R ∈ Submodule.span K (M '' ((B.erase (Classical.choose hBne) : Finset ι) : Set ι)) := by
          let j₀ : B := ⟨Classical.choose hBne, Classical.choose_spec hBne⟩
          have hP_ne_span : ∃ Q' ∈ V_old ⊓ V_B, ∀ c : K, Q' ≠ c • P := by
            by_contra hall; push Not at hall
            have hle1 : V_old ⊓ V_B ≤ Submodule.span K {P} := fun Q' hQ' => by
              obtain ⟨c, hc⟩ := hall Q' hQ'
              exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
            have := (Submodule.finrank_mono hle1).trans (by rw [finrank_span_singleton hP_ne0])
            omega
          obtain ⟨Q', hQ'_mem, hQ'_ind⟩ := hP_ne_span
          have hQ'_rep : ∃ β : B → K, Q' = ∑ j : B, β j • M j.val := by
            have heq : M '' (B : Set ι) = Set.range (fun j : B => M j.val) := by ext m; simp
            have hQ'_sp : Q' ∈ Submodule.span K (Set.range fun j : B => M j.val) :=
              heq ▸ hQ'_mem.2
            obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hQ'_sp
            exact ⟨fun j => f j, by simpa [Finsupp.sum_fintype] using hf.symm⟩
          obtain ⟨β, hβ_eq⟩ := hQ'_rep
          refine ⟨Q' - (β j₀ / α j₀) • P, (V_old ⊓ V_B).sub_mem hQ'_mem ((V_old ⊓ V_B).smul_mem _ hP_mem),
            fun h0 => hQ'_ind (β j₀ / α j₀) (sub_eq_zero.mp h0), ?_⟩
          have : Q' - (β j₀ / α j₀) • P = ∑ j : B, (β j - (β j₀ / α j₀) * α j) • M j.val := by
            simp only [hα_eq, hβ_eq, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, sub_smul]
          rw [this]
          refine Submodule.sum_mem _ fun j _ => ?_
          by_cases heq : j = j₀
          · subst heq; simp [div_mul_cancel₀ _ (hα_ne j₀)]
          · exact Submodule.smul_mem _ _ (Submodule.subset_span
              ⟨j.val, Finset.mem_erase.mpr ⟨fun h => heq (Subtype.ext h), j.property⟩, rfl⟩)
        obtain ⟨R, hR_mem, hR_ne0, hR_er⟩ := hPQ_li
        let j₀_val := Classical.choose hBne
        have hne_er : (B.erase j₀_val).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.coe_empty, Set.image_empty, Submodule.span_empty] at hR_er
          exact hR_ne0 hR_er
        exact hBmin (B.erase j₀_val) (Finset.card_erase_lt_of_mem (Classical.choose_spec hBne))
          ⟨(Finset.erase_subset _ _).trans hBsub, hne_er, fun hbot => by
            have hm : R ∈ V_old ⊓ Submodule.span K (M '' ((B.erase j₀_val : Finset ι) : Set ι)) :=
              ⟨hR_mem.1, hR_er⟩
            rw [hbot] at hm; exact hR_ne0 hm⟩
      -- `finrank V_new = finrank V_old + b' - 1`!
      let T' := T ∪ B
      have hV_new : finrank K (Submodule.span K (M '' (T' : Set ι))) + 1 =
          finrank K V_old + b' := by
        have hsup : Submodule.span K (M '' (T' : Set ι)) = V_old ⊔ V_B := by
          rw [show (T' : Set ι) = (T : Set ι) ∪ (B : Set ι) by simp [T'], Set.image_union,
            Submodule.span_union]
        rw [hsup]
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq V_old V_B
        rw [hVB_dim, hinf_dim] at hmod; omega
      -- Factor `P = X * Y` with `X : Fin a × B` (cols `α j • x j`) and `Y : B × Fin b` (rows `y j`)!
      let X : Matrix (Fin a) B K := Matrix.of fun r j => α j * x j.val r
      let Y : Matrix B (Fin b) K := Matrix.of fun j c => y j.val c
      have hXY : X * Y = P := by
        ext r c
        rw [hα_eq]
        simp [X, Y, M, Matrix.mul_apply, Matrix.sum_apply, smul_eq_mul, mul_assoc]
      let X_old := Submodule.span K (x '' (T : Set ι))
      let Y_old := Submodule.span K (y '' (T : Set ι))
      let X_new := Submodule.span K (x '' (T' : Set ι))
      let Y_new := Submodule.span K (y '' (T' : Set ι))
      let qX : (Fin a → K) →ₗ[K] (Fin a → K) ⧸ X_old := X_old.mkQ
      let qY : (Fin b → K) →ₗ[K] (Fin b → K) ⧸ Y_old := Y_old.mkQ
      let fX : (B → K) →ₗ[K] (Fin a → K) ⧸ X_old := qX.comp X.mulVecLin
      let fY : (B → K) →ₗ[K] (Fin b → K) ⧸ Y_old := qY.comp Yᵀ.mulVecLin
      -- `finrank X_new = finrank X_old + finrank (range fX)` and same for `Y`!
      have hrX : finrank K X_new = finrank K X_old + finrank K (LinearMap.range fX) := by
        have hq_rng : LinearMap.range (qX.comp X_new.subtype) = LinearMap.range fX := by
          ext v; constructor
          · rintro ⟨⟨w, hw⟩, rfl⟩
            have hsup : X_new = X_old ⊔ Submodule.span K (x '' (B : Set ι)) := by
              change Submodule.span K (x '' (T' : Set ι)) = _
              rw [show (T' : Set ι) = (T : Set ι) ∪ (B : Set ι) by simp [T'], Set.image_union,
                Submodule.span_union]
            rw [hsup, Submodule.mem_sup] at hw
            obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hw
            have hq1 : qX w₁ = 0 := (Submodule.Quotient.mk_eq_zero X_old).mpr hw₁
            suffices h : qX w₂ ∈ LinearMap.range fX by
              simpa [map_add, hq1] using h
            refine Submodule.span_induction (p := fun w _ => qX w ∈ LinearMap.range fX) ?_
              (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
              (fun t _ _ h1 => by rw [map_smul]; exact Submodule.smul_mem _ t h1) hw₂
            rintro _ ⟨i, hi, rfl⟩
            refine ⟨Pi.single ⟨i, hi⟩ (α ⟨i, hi⟩)⁻¹, ?_⟩
            show qX (X *ᵥ Pi.single ⟨i, hi⟩ (α ⟨i, hi⟩)⁻¹) = qX (x i)
            congr 1; ext r; simp [X, Matrix.mulVec, dotProduct, Pi.single_apply,
              mul_right_comm _ _ (α ⟨i, hi⟩)⁻¹, mul_inv_cancel₀ (hα_ne ⟨i, hi⟩)]
          · rintro ⟨u, rfl⟩
            refine ⟨⟨X *ᵥ u, ?_⟩, rfl⟩
            have : X *ᵥ u = ∑ j : B, (u j * α j) • x j.val := by
              ext r; simp [X, Matrix.mulVec, dotProduct, mul_comm, mul_left_comm]
            rw [this]
            exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
              (Submodule.subset_span ⟨j.val, Finset.mem_union_right T j.property, rfl⟩)
        have hker : finrank K (LinearMap.ker (qX.comp X_new.subtype)) = finrank K X_old := by
          have heq : (LinearMap.ker (qX.comp X_new.subtype)).map X_new.subtype = X_old := by
            ext w; constructor
            · rintro ⟨⟨w, _⟩, h0, rfl⟩; exact (Submodule.Quotient.mk_eq_zero X_old).mp h0
            · intro hw
              exact ⟨⟨w, Submodule.span_mono (Set.image_mono Finset.subset_union_left) hw⟩,
                (Submodule.Quotient.mk_eq_zero X_old).mpr hw, rfl⟩
          rw [(Submodule.equivMapOfInjective X_new.subtype X_new.subtype_injective _).finrank_eq, heq]
        have hnull := LinearMap.finrank_range_add_finrank_ker (qX.comp X_new.subtype)
        rw [hq_rng, hker] at hnull; omega
      have hrY : finrank K Y_new = finrank K Y_old + finrank K (LinearMap.range fY) := by
        have hq_rng : LinearMap.range (qY.comp Y_new.subtype) = LinearMap.range fY := by
          ext v; constructor
          · rintro ⟨⟨w, hw⟩, rfl⟩
            have hsup : Y_new = Y_old ⊔ Submodule.span K (y '' (B : Set ι)) := by
              change Submodule.span K (y '' (T' : Set ι)) = _
              rw [show (T' : Set ι) = (T : Set ι) ∪ (B : Set ι) by simp [T'], Set.image_union,
                Submodule.span_union]
            rw [hsup, Submodule.mem_sup] at hw
            obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hw
            have hq1 : qY w₁ = 0 := (Submodule.Quotient.mk_eq_zero Y_old).mpr hw₁
            suffices h : qY w₂ ∈ LinearMap.range fY by simpa [map_add, hq1] using h
            refine Submodule.span_induction (p := fun w _ => qY w ∈ LinearMap.range fY) ?_
              (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
              (fun t _ _ h1 => by rw [map_smul]; exact Submodule.smul_mem _ t h1) hw₂
            rintro _ ⟨i, hi, rfl⟩
            refine ⟨Pi.single ⟨i, hi⟩ 1, ?_⟩
            show qY (Yᵀ *ᵥ Pi.single ⟨i, hi⟩ 1) = qY (y i)
            congr 1; ext c; simp [Y, Matrix.mulVec, dotProduct, Pi.single_apply]
          · rintro ⟨u, rfl⟩
            refine ⟨⟨Yᵀ *ᵥ u, ?_⟩, rfl⟩
            have : Yᵀ *ᵥ u = ∑ j : B, u j • y j.val := by
              ext c; simp [Y, Matrix.mulVec, dotProduct, mul_comm]
            rw [this]
            exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
              (Submodule.subset_span ⟨j.val, Finset.mem_union_right T j.property, rfl⟩)
        have hker : finrank K (LinearMap.ker (qY.comp Y_new.subtype)) = finrank K Y_old := by
          have heq : (LinearMap.ker (qY.comp Y_new.subtype)).map Y_new.subtype = Y_old := by
            ext w; constructor
            · rintro ⟨⟨w, _⟩, h0, rfl⟩; exact (Submodule.Quotient.mk_eq_zero Y_old).mp h0
            · intro hw
              exact ⟨⟨w, Submodule.span_mono (Set.image_mono Finset.subset_union_left) hw⟩,
                (Submodule.Quotient.mk_eq_zero Y_old).mpr hw, rfl⟩
          rw [(Submodule.equivMapOfInjective Y_new.subtype Y_new.subtype_injective _).finrank_eq, heq]
        have hnull := LinearMap.finrank_range_add_finrank_ker (qY.comp Y_new.subtype)
        rw [hq_rng, hker] at hnull; omega
      -- Since `P = X * Y ∈ V_old`, every col of `P` is in `X_old` (`im Y ≤ ker fX`)
      -- and every row of `P` is in `Y_old` (`im Xᵀ ≤ ker fY`)!
      have hP_col : ∀ c : Fin b, P.col c ∈ X_old := fun c =>
        Submodule.span_induction (p := fun (Q : Matrix (Fin a) (Fin b) K) _ => Q.col c ∈ X_old)
          (fun Q hQ => by
            obtain ⟨i, hi, rfl⟩ := hQ
            have hcol : (M i).col c = y i c • x i := by
              ext r; simp [M, Matrix.col_apply, smul_eq_mul, mul_comm]
            rw [hcol]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
          (by show (0 : Matrix (Fin a) (Fin b) K).col c ∈ X_old; exact X_old.zero_mem)
          (fun _ _ _ _ h1 h2 => X_old.add_mem h1 h2)
          (fun t _ _ h1 => X_old.smul_mem t h1) hP_old
      have hP_row : ∀ r : Fin a, P.row r ∈ Y_old := fun r =>
        Submodule.span_induction (p := fun (Q : Matrix (Fin a) (Fin b) K) _ => Q.row r ∈ Y_old)
          (fun Q hQ => by
            obtain ⟨i, hi, rfl⟩ := hQ
            have hrow : (M i).row r = x i r • y i := by
              ext c; simp [M, Matrix.row_apply, smul_eq_mul]
            rw [hrow]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
          (by show (0 : Matrix (Fin a) (Fin b) K).row r ∈ Y_old; exact Y_old.zero_mem)
          (fun _ _ _ _ h1 h2 => Y_old.add_mem h1 h2)
          (fun t _ _ h1 => Y_old.smul_mem t h1) hP_old
      have himY_le : LinearMap.range Y.mulVecLin ≤ LinearMap.ker fX := by
        rintro _ ⟨v, rfl⟩
        change qX (X *ᵥ (Y *ᵥ v)) = 0
        rw [Matrix.mulVec_mulVec, hXY]
        refine (Submodule.Quotient.mk_eq_zero X_old).mpr ?_
        have : P *ᵥ v = ∑ c : Fin b, v c • P.col c := by
          ext r; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
        rw [this]; exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hP_col c)
      have himXt_le : LinearMap.range Xᵀ.mulVecLin ≤ LinearMap.ker fY := by
        rintro _ ⟨w, rfl⟩
        change qY (Yᵀ *ᵥ (Xᵀ *ᵥ w)) = 0
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hXY]
        refine (Submodule.Quotient.mk_eq_zero Y_old).mpr ?_
        have : Pᵀ *ᵥ w = ∑ r : Fin a, w r • P.row r := by
          ext c; simp [Matrix.mulVec, dotProduct, Matrix.row_apply, Matrix.transpose_apply, mul_comm]
        rw [this]; exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hP_row r)
      have hnullX := LinearMap.finrank_range_add_finrank_ker fX
      have hnullY := LinearMap.finrank_range_add_finrank_ker fY
      have hnullXm := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
      have hnullYm := LinearMap.finrank_range_add_finrank_ker Yᵀ.mulVecLin
      rw [Module.finrank_pi, Fintype.card_coe] at hnullX hnullY hnullXm hnullYm
      have hrY_eq : finrank K (LinearMap.range Y.mulVecLin) = finrank K (LinearMap.range Yᵀ.mulVecLin) := by
        change Y.rank = Yᵀ.rank; exact (Matrix.rank_transpose Y).symm
      have hrX_eq : finrank K (LinearMap.range Xᵀ.mulVecLin) = finrank K (LinearMap.range X.mulVecLin) := by
        change Xᵀ.rank = X.rank; exact Matrix.rank_transpose X
      have h1 : finrank K (LinearMap.range fX) + finrank K (LinearMap.range Yᵀ.mulVecLin) ≤ b' := by
        have := Submodule.finrank_mono himY_le; rw [hrY_eq] at this; omega
      have h2 : finrank K (LinearMap.range X.mulVecLin) + finrank K (LinearMap.range fY) ≤ b' := by
        have := Submodule.finrank_mono himXt_le; rw [hrX_eq] at this; omega
      have hfX_le : finrank K (LinearMap.range fX) ≤ finrank K (LinearMap.range X.mulVecLin) := by
        have hle : LinearMap.ker X.mulVecLin ≤ LinearMap.ker fX := fun u hu => by
          change qX (X *ᵥ u) = 0; rw [show X *ᵥ u = 0 from hu, map_zero]
        have := Submodule.finrank_mono hle; omega
      have hfY_le : finrank K (LinearMap.range fY) ≤ finrank K (LinearMap.range Yᵀ.mulVecLin) := by
        have hle : LinearMap.ker Yᵀ.mulVecLin ≤ LinearMap.ker fY := fun u hu => by
          change qY (Yᵀ *ᵥ u) = 0; rw [show Yᵀ *ᵥ u = 0 from hu, map_zero]
        have := Submodule.finrank_mono hle; omega
      -- Crucial strict inequality `rX + rY ≤ b' - 1`: equality forces `im Y ≤ ker X`, so `P = 0`!
      have hstrict : finrank K (LinearMap.range fX) + finrank K (LinearMap.range fY) + 1 ≤ b' := by
        by_contra hge
        have hkeq : LinearMap.ker X.mulVecLin = LinearMap.ker fX :=
          Submodule.eq_of_le_of_finrank_eq
            (fun u hu => by change qX (X *ᵥ u) = 0; rw [show X *ᵥ u = 0 from hu, map_zero])
            (by omega)
        have hXY0 : X * Y = 0 := by
          ext r c
          have hmem : Y.col c ∈ LinearMap.ker X.mulVecLin :=
            hkeq.symm ▸ himY_le ⟨Pi.single c 1, by ext j; simp [Y, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using congrFun hmem r
        exact hP_ne0 (hXY ▸ hXY0)
      -- Recurse on `T' = T ∪ B`!
      have hT'_sub : T' ⊆ S := Finset.union_subset hTS (hBsub.trans Finset.sdiff_subset)
      have hcard_lt : (S \ T').card < k := by
        have hsub : S \ T' ⊂ S \ T := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
            Finset.subset_union_left, ?_⟩
          obtain ⟨j, hj⟩ := hBne
          intro heq
          have hm : j ∈ S \ T := hBsub hj
          rw [← heq] at hm
          exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right T hj)
        exact (Finset.card_lt_card hsub).trans_eq hcard
      exact ih (S \ T').card hcard_lt T' hT'_sub (hTne.mono Finset.subset_union_left) rfl
        (by dsimp only [X_new, Y_new, X_old, Y_old, V_old, b'] at hrX hrY hV_new hstrict ⊢; omega)
    · -- `S \ T = ∅`, so `T = S`!
      have hTS_eq : T = S := Finset.Subset.antisymm hTS (by
        intro i hi; by_contra hni
        exact hrem ⟨i, Finset.mem_sdiff.mpr ⟨hi, hni⟩⟩)
      rwa [← hTS_eq]

/-- Restrict a vector `w : Fin r → K` to a subset `G : Finset (Fin r)`. -/
def restrictVec {r : ℕ} (G : Finset (Fin r)) (w : Fin r → K) : Fin r → K :=
  fun i => if i ∈ G then w i else 0

/-- **`lem:component` (Peng–Wu) for `⟨3, 4, 5⟩`, `r ≤ 38`**: over any algebraically closed field
`K` (arbitrary characteristic), `2 ≤ d → d + 2 ≤ e`! -/
theorem component_growth [IsAlgClosed K] {r : ℕ} (nd : NormAlgData K 3 3 5 r) (hr : r ≤ 38)
    (h245 : ∀ r', Nonempty (TraceAlg K 2 4 5 r') → 32 ≤ r')
    (hd : 2 ≤ finrank K nd.Dsub) :
    finrank K nd.Dsub + 2 ≤ finrank K nd.Esub := by
  classical
  -- Support of `Esub`!
  let SE : Finset (Fin r) := Finset.univ.filter fun i => ∃ w ∈ nd.Esub, w i ≠ 0
  have hE_supp : ∀ w ∈ nd.Esub, ∀ i, i ∉ SE → w i = 0 := fun w hw i hi => by
    by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, w, hw, hne⟩)
  -- Helper: if `G ⊆ SE` is nonempty and `∀ w ∈ E, restrictVec G w ∈ E`, then `dim D[G] + 1 ≤ dim E[G]`!
  let DOn (G : Finset (Fin r)) : Submodule K (Fin r → K) := {
    carrier := {y ∈ nd.Dsub | ∀ i, i ∉ G → y i = 0}
    add_mem' := fun ⟨h1, s1⟩ ⟨h2, s2⟩ => ⟨nd.Dsub.add_mem h1 h2, fun i hi => by simp [s1 i hi, s2 i hi]⟩
    zero_mem' := ⟨nd.Dsub.zero_mem, fun _ _ => rfl⟩
    smul_mem' := fun c _ ⟨h1, s1⟩ => ⟨nd.Dsub.smul_mem c h1, fun i hi => by simp [s1 i hi]⟩
  }
  let EOn (G : Finset (Fin r)) : Submodule K (Fin r → K) := {
    carrier := {w ∈ nd.Esub | ∀ i, i ∉ G → w i = 0}
    add_mem' := fun ⟨h1, s1⟩ ⟨h2, s2⟩ => ⟨nd.Esub.add_mem h1 h2, fun i hi => by simp [s1 i hi, s2 i hi]⟩
    zero_mem' := ⟨nd.Esub.zero_mem, fun _ _ => rfl⟩
    smul_mem' := fun c _ ⟨h1, s1⟩ => ⟨nd.Esub.smul_mem c h1, fun i hi => by simp [s1 i hi]⟩
  }
  have hDE_le : ∀ G, DOn G ≤ EOn G := fun G y ⟨hyD, hyG⟩ => ⟨nd.Dsub_le_Esub hyD, hyG⟩
  have hD_proj : ∀ G, (∀ w ∈ nd.Esub, restrictVec G w ∈ nd.Esub) →
      ∀ y ∈ nd.Dsub, restrictVec G y ∈ DOn G := fun G hpr y hy => by
    refine ⟨?_, fun i hi => by simp [restrictVec, hi]⟩
    intro m hm
    have hmul : m * restrictVec G y = restrictVec G (m * y) := by
      ext i; simp only [Pi.mul_apply, restrictVec]; split_ifs <;> simp
    rw [hmul]
    exact nd.Esub_le_Nsub (hpr (m * y) (mul_mem_prodSub hm hy))
  have hE_eq_MD : ∀ G, (∀ w ∈ nd.Esub, restrictVec G w ∈ nd.Esub) →
      EOn G = prodSub nd.Msub (DOn G) := fun G hpr => by
    apply le_antisymm
    · intro w ⟨hwE, hwG⟩
      have hres : restrictVec G w = w := by
        ext i; simp only [restrictVec]; split_ifs with hi
        · rfl
        · exact (hwG i hi).symm
      rw [← hres]
      refine Submodule.span_induction (p := fun w _ => restrictVec G w ∈ prodSub nd.Msub (DOn G)) ?_
        (by convert Submodule.zero_mem _; ext i; simp [restrictVec])
        (fun w₁ w₂ _ _ h1 h2 => by
          convert Submodule.add_mem _ h1 h2 using 1; ext i; simp only [restrictVec, Pi.add_apply]; split_ifs <;> simp)
        (fun c w₁ _ h1 => by
          convert Submodule.smul_mem _ c h1 using 1; ext i; simp only [restrictVec, Pi.smul_apply]; split_ifs <;> simp) hwE
      rintro _ ⟨m, hm, y, hy, rfl⟩
      have : restrictVec G (m * y) = m * restrictVec G y := by
        ext i; simp only [Pi.mul_apply, restrictVec]; split_ifs <;> simp
      rw [this]; exact mul_mem_prodSub hm (hD_proj G hpr y hy)
    · refine prodSub_le_iff.mpr fun m hm y ⟨hyD, hyG⟩ =>
        ⟨mul_mem_prodSub hm hyD, fun i hi => by simp [hyG i hi]⟩
  have hgrow1 : ∀ G : Finset (Fin r), G ⊆ SE → G.Nonempty →
      (∀ w ∈ nd.Esub, restrictVec G w ∈ nd.Esub) →
      finrank K (DOn G) + 1 ≤ finrank K (EOn G) := by
    intro G hGSE hGne hpr
    have hEne : EOn G ≠ ⊥ := by
      obtain ⟨i₀, hi₀⟩ := hGne
      obtain ⟨w, hwE, hwi⟩ := (Finset.mem_filter.mp (hGSE hi₀)).2
      intro hbot
      have hm : restrictVec G w ∈ EOn G := ⟨hpr w hwE, fun i hi => by simp [restrictVec, hi]⟩
      rw [hbot] at hm
      exact hwi (by simpa [restrictVec, hi₀] using congrFun hm i₀)
    have hle := Submodule.finrank_mono (hDE_le G)
    by_contra hnot
    have heq : DOn G = EOn G := Submodule.eq_of_le_of_finrank_eq (hDE_le G) (by omega)
    -- `M * D[G] ⊆ D[G]`! Pick an equivalence class `C ⊆ G` of `i ~ j ↔ ∀ u, mVec u i = mVec u j`!
    obtain ⟨i₀, hi₀⟩ := hGne
    let C : Finset (Fin r) := G.filter fun i => ∀ u : Fin 3 → K, nd.mVec u i = nd.mVec u i₀
    let Grest : Finset (Fin r) := G \ C
    -- Pick a linear combination `m = mVec u ∈ M` separating `i₀` from every `j ∈ Grest`!
    have hex_sep : ∃ u : Fin 3 → K, ∀ j ∈ Grest, nd.mVec u j ≠ nd.mVec u i₀ := by
      -- Over infinite field `K`, a finite union of proper hyperplanes does not cover `K³`!
      have hnot_cov : ∀ (F : Finset (Fin r)),
          (∀ j ∈ F, ∃ u : Fin 3 → K, nd.mVec u j ≠ nd.mVec u i₀) →
          ∃ u : Fin 3 → K, ∀ j ∈ F, nd.mVec u j ≠ nd.mVec u i₀ := fun F => by
        induction F using Finset.induction_on with
        | empty => intro _; exact ⟨0, by simp⟩
        | @insert a F ha ih =>
          intro hF
          obtain ⟨u₁, hu₁⟩ := hF a (Finset.mem_insert_self a F)
          obtain ⟨u₂, hu₂⟩ := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
          -- For all `t ∈ K` except finitely many, `u₁ + t • u₂` works!
          let bad : Finset K := (insert a F).biUnion fun j =>
            if nd.mVec u₂ j - nd.mVec u₂ i₀ = 0 then ∅
            else {-(nd.mVec u₁ j - nd.mVec u₁ i₀) / (nd.mVec u₂ j - nd.mVec u₂ i₀)}
          obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
          refine ⟨u₁ + t • u₂, fun j hj heq => ?_⟩
          have hlin : (nd.mVec u₁ j - nd.mVec u₁ i₀) + t * (nd.mVec u₂ j - nd.mVec u₂ i₀) = 0 := by
            simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq
            linear_combination heq
          by_cases h2 : nd.mVec u₂ j - nd.mVec u₂ i₀ = 0
          · rw [h2, mul_zero, add_zero] at hlin
            have : j = a := by
              rcases Finset.mem_insert.mp hj with rfl | hjF
              · rfl
              · exact absurd (sub_eq_zero.mp h2) (hu₂ j hjF)
            subst this; exact hu₁ (sub_eq_zero.mp hlin)
          · apply ht
            refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
            simp only [h2, ↓reduceIte, Finset.mem_singleton]
            exact eq_div_of_mul_eq h2 (by linear_combination hlin)
      exact hnot_cov Grest fun j hj => by
        by_contra hall; push Not at hall
        exact (Finset.mem_sdiff.mp hj).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hall⟩)
    obtain ⟨u_sep, hu_sep⟩ := hex_sep
    -- `m := nd.mVec u_sep` preserves `DOn G` (`m * y ∈ EOn G = DOn G` for all `y ∈ DOn G`)!
    have hmul_pres : ∀ y ∈ DOn G, nd.mVec u_sep * y ∈ DOn G := fun y hy => by
      rw [heq, hE_eq_MD G hpr]; exact mul_mem_prodSub ⟨u_sep, rfl⟩ hy
    -- Multiply by `∏_{j ∈ Grest} (m - m j • 1)` to project onto `C`!
    have hprod_pres : ∀ (F : Finset (Fin r)) (y : Fin r → K), y ∈ DOn G →
        (fun i => (∏ j ∈ F, (nd.mVec u_sep i - nd.mVec u_sep j)) * y i) ∈ DOn G := fun F => by
      induction F using Finset.induction_on with
      | empty => intro y hy; simpa using hy
      | @insert j F hj ih =>
        intro y hy
        have hstep := ih y hy
        have h1 := hmul_pres _ hstep
        have h2 := (DOn G).sub_mem h1 ((DOn G).smul_mem (nd.mVec u_sep j) hstep)
        convert h2 using 1; ext i; simp [Finset.prod_insert hj]; ring
    -- Pick `w ∈ EOn G` nonzero at `i₀` (hence `w ∈ DOn G`!) and project to `y_C` supported on `C`!
    obtain ⟨w₀, hw₀E, hw₀i⟩ := (Finset.mem_filter.mp (hGSE hi₀)).2
    have hw₀_D : restrictVec G w₀ ∈ DOn G := by
      rw [heq]; exact ⟨hpr w₀ hw₀E, fun i hi => by simp [restrictVec, hi]⟩
    let yC : Fin r → K := fun i =>
      (∏ j ∈ Grest, (nd.mVec u_sep i - nd.mVec u_sep j)) * restrictVec G w₀ i
    have hyC_D : yC ∈ DOn G := hprod_pres Grest _ hw₀_D
    have hyC_ne : yC ≠ 0 := fun h0 => by
      have hi := congrFun h0 i₀
      simp only [yC, restrictVec, hi₀, ↓reduceIte, Pi.zero_apply] at hi
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hu_sep j hj).symm)
        hw₀i hi
    have hyC_supp : ∀ i, yC i ≠ 0 → i ∈ C := fun i hi => by
      by_cases hiG : i ∈ G
      · by_contra hniC
        have hj : i ∈ Grest := Finset.mem_sdiff.mpr ⟨hiG, hniC⟩
        have h0 : ∏ j ∈ Grest, (nd.mVec u_sep i - nd.mVec u_sep j) = 0 :=
          Finset.prod_eq_zero hj (sub_self _)
        exact hi (by simp [yC, h0])
      · exact absurd (by simp [yC, restrictVec, hiG]) hi
    -- `finrank (M * yC) = 1`! Contradicts `column_ruling` + `line_no_test`!
    have hMy_dim1 : finrank K (prodSub nd.Msub (Submodule.span K {yC})) = 1 := by
      have hle : prodSub nd.Msub (Submodule.span K {yC}) ≤ Submodule.span K {yC} := by
        refine prodSub_le_iff.mpr ?_
        rintro _ ⟨u, rfl⟩ z hz
        rw [Submodule.mem_span_singleton] at hz; obtain ⟨c, rfl⟩ := hz
        refine Submodule.mem_span_singleton.mpr ⟨c * nd.mVec u i₀, ?_⟩
        ext i; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
        by_cases hyi : yC i = 0
        · simp [hyi]
        · have hu_eq : nd.mVec u i = nd.mVec u i₀ := (Finset.mem_filter.mp (hyC_supp i hyi)).2 u
          rw [hu_eq]; ring
      have hge : Submodule.span K {yC} ≤ prodSub nd.Msub (Submodule.span K {yC}) :=
        Submodule.span_le.mpr fun _ h => by
          rw [Set.mem_singleton_iff.mp h]
          simpa using mul_mem_prodSub nd.one_mem_Msub (Submodule.subset_span (Set.mem_singleton _))
      rw [le_antisymm hle hge, finrank_span_singleton hyC_ne]
    obtain ⟨I, hI_dim, hI_cols, hI_le⟩ := column_ruling nd ⟨yC, hyC_D.1⟩ hyC_ne
    rw [hMy_dim1] at hI_dim
    have heqG : (@Finset.filter (Fin r) (fun i => (⟨yC, hyC_D.1⟩ : nd.Dsub).val i ≠ 0) (Classical.decPred _) Finset.univ) =
        Finset.univ.filter (fun i => yC i ≠ 0) := by
      ext i; rw [@Finset.mem_filter, Finset.mem_filter]
    rw [heqG] at hI_cols hI_le
    let GI : Finset (Fin r) := Finset.univ.filter fun i => colsIn nd.alg.U I i
    have hsubG : (Finset.univ.filter fun i => yC i ≠ 0) ⊆ GI := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI_cols i hi⟩
    have hmono : finrank K (suppTests nd.alg (Finset.univ.filter fun i => yC i ≠ 0)) ≤
        finrank K (suppTests nd.alg GI) :=
      Submodule.finrank_mono fun M hM i hi => hM i (fun h => hi (hsubG h))
    have h0 := line_no_test nd hr h245 I hI_dim GI (fun i hi => (Finset.mem_filter.mp hi).2)
    omega
  -- Now assume for contradiction `e ≤ d + 1`!
  by_contra hlt
  have he_le : finrank K nd.Esub ≤ finrank K nd.Dsub + 1 := by omega
  have hSE_ne : SE.Nonempty := by
    have hEpos : 0 < finrank K nd.Esub :=
      lt_of_lt_of_le (by omega) (Submodule.finrank_mono nd.Dsub_le_Esub)
    obtain ⟨w, hwE, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := nd.Esub)
      (fun h => by rw [h, finrank_bot] at hEpos; omega)
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext h)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, w, hwE, hi⟩⟩
  -- Pick a minimal nonempty `G ⊆ SE` preserved by `restrictVec G`!
  let Good (G : Finset (Fin r)) : Prop :=
    G ⊆ SE ∧ G.Nonempty ∧ ∀ w ∈ nd.Esub, restrictVec G w ∈ nd.Esub
  have hhexG : ∃ n, ∃ G : Finset (Fin r), G.card = n ∧ Good G :=
    ⟨SE.card, SE, rfl, Finset.Subset.refl _, hSE_ne, fun w hw => by
      have : restrictVec SE w = w := by
        ext i; simp only [restrictVec]; split_ifs with hi; rfl; exact (hE_supp w hw i hi).symm
      rwa [this]⟩
  obtain ⟨G, hGcard_eq, hGSE, hGne, hGpr⟩ := Nat.find_spec hhexG
  have hGmin : ∀ G' : Finset (Fin r), G'.card < G.card → ¬ Good G' := fun G' hlt' hP' =>
    Nat.find_min hhexG (hGcard_eq ▸ hlt') ⟨G', rfl, hP'⟩
  -- Since `e ≤ d + 1`, `SE \ G` must be empty (otherwise BOTH `G` and `SE \ G` grow by ≥ 1)!
  have hG_eq_SE : G = SE := by
    by_contra hne
    let G2 := SE \ G
    have hG2_ne : G2.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hne (Finset.Subset.antisymm hGSE (fun i hi => by
        by_contra hni
        have hm : i ∈ G2 := Finset.mem_sdiff.mpr ⟨hi, hni⟩
        rw [hemp] at hm; exact Finset.notMem_empty i hm))
    have hG2_pr : ∀ w ∈ nd.Esub, restrictVec G2 w ∈ nd.Esub := fun w hw => by
      have : restrictVec G2 w = w - restrictVec G w := by
        ext i; simp only [restrictVec, Pi.sub_apply, G2, Finset.mem_sdiff]
        by_cases h1 : i ∈ SE
        · by_cases h2 : i ∈ G <;> simp [h1, h2]
        · simp [h1, show i ∉ G from fun h => h1 (hGSE h), hE_supp w hw i h1]
      rw [this]; exact nd.Esub.sub_mem hw (hGpr w hw)
    have hg1 := hgrow1 G hGSE hGne hGpr
    have hg2 := hgrow1 G2 Finset.sdiff_subset hG2_ne hG2_pr
    have hE_split : finrank K (EOn G) + finrank K (EOn G2) = finrank K nd.Esub := by
      let f : (EOn G × EOn G2) ≃ₗ[K] nd.Esub := {
        toFun := fun ⟨a, b⟩ => ⟨a.val + b.val, nd.Esub.add_mem a.property.1 b.property.1⟩
        invFun := fun w => (⟨restrictVec G w.val, hGpr w.val w.property, fun i hi => by simp [restrictVec, hi]⟩,
          ⟨restrictVec G2 w.val, hG2_pr w.val w.property, fun i hi => by simp [restrictVec, hi]⟩)
        left_inv := fun ⟨a, b⟩ => Prod.ext
          (Subtype.ext (by
            ext i; simp only [restrictVec, Pi.add_apply]; split_ifs with hi
            · simp [b.property.2 i (fun h => (Finset.mem_sdiff.mp h).2 hi)]
            · simp [a.property.2 i hi]))
          (Subtype.ext (by
            ext i; simp only [restrictVec, Pi.add_apply]; split_ifs with hi
            · simp [a.property.2 i (Finset.mem_sdiff.mp hi).2]
            · simp [b.property.2 i hi]))
        right_inv := fun w => Subtype.ext (by
          ext i; simp only [restrictVec, Pi.add_apply, G2, Finset.mem_sdiff]
          by_cases h1 : i ∈ SE
          · by_cases h2 : i ∈ G <;> simp [h1, h2]
          · simp [h1, show i ∉ G from fun h => h1 (hGSE h), hE_supp w.val w.property i h1])
        map_add' := fun _ _ => Subtype.ext (by dsimp; abel)
        map_smul' := fun _ _ => Subtype.ext (by simp [smul_add])
      }
      rw [← f.finrank_eq, Module.finrank_prod]
    have hD_split : finrank K (DOn G) + finrank K (DOn G2) = finrank K nd.Dsub := by
      let f : (DOn G × DOn G2) ≃ₗ[K] nd.Dsub := {
        toFun := fun ⟨a, b⟩ => ⟨a.val + b.val, nd.Dsub.add_mem a.property.1 b.property.1⟩
        invFun := fun y => (⟨restrictVec G y.val, hD_proj G hGpr y.val y.property⟩,
          ⟨restrictVec G2 y.val, hD_proj G2 hG2_pr y.val y.property⟩)
        left_inv := fun ⟨a, b⟩ => Prod.ext
          (Subtype.ext (by
            ext i; simp only [restrictVec, Pi.add_apply]; split_ifs with hi
            · simp [b.property.2 i (fun h => (Finset.mem_sdiff.mp h).2 hi)]
            · simp [a.property.2 i hi]))
          (Subtype.ext (by
            ext i; simp only [restrictVec, Pi.add_apply]; split_ifs with hi
            · simp [a.property.2 i (Finset.mem_sdiff.mp hi).2]
            · simp [b.property.2 i hi]))
        right_inv := fun y => Subtype.ext (by
          ext i; simp only [restrictVec, Pi.add_apply, G2, Finset.mem_sdiff]
          by_cases h1 : i ∈ SE
          · by_cases h2 : i ∈ G <;> simp [h1, h2]
          · simp [h1, show i ∉ G from fun h => h1 (hGSE h), hE_supp y.val (nd.Dsub_le_Esub y.property) i h1])
        map_add' := fun _ _ => Subtype.ext (by dsimp; abel)
        map_smul' := fun _ _ => Subtype.ext (by simp [smul_add])
      }
      rw [← f.finrank_eq, Module.finrank_prod]
    omega
  -- `G = SE` is indecomposable! Apply `connected_rank1_bound` to `M|_G ⊗ D`!
  let restrictLin : (Fin r → K) →ₗ[K] (Fin r → K) := {
    toFun := restrictVec G
    map_add' := fun _ _ => by ext i; simp only [restrictVec, Pi.add_apply]; split_ifs <;> simp
    map_smul' := fun _ _ => by ext i; simp only [restrictVec, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
  }
  let MG : Submodule K (Fin r → K) := nd.Msub.map restrictLin
  obtain ⟨bM⟩ : Nonempty (Module.Basis (Fin (finrank K MG)) K MG) := ⟨Module.finBasis K MG⟩
  obtain ⟨bD⟩ : Nonempty (Module.Basis (Fin (finrank K nd.Dsub)) K nd.Dsub) := ⟨Module.finBasis K nd.Dsub⟩
  let xVec (i : Fin r) : Fin (finrank K MG) → K := fun α => (bM α).val i
  let yVec (i : Fin r) : Fin (finrank K nd.Dsub) → K := fun β => (bD β).val i
  let Mat (i : Fin r) : Matrix (Fin (finrank K MG)) (Fin (finrank K nd.Dsub)) K :=
    Matrix.of fun α β => xVec i α * yVec i β
  have hx0 : ∀ i ∈ G, xVec i ≠ 0 := fun i hi h0 => by
    have h1G : restrictVec G 1 ∈ MG := ⟨1, nd.one_mem_Msub, rfl⟩
    have := congrArg (fun v => v.val i) (bM.sum_repr ⟨restrictVec G 1, h1G⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, show ∀ α, (bM α).val i = 0 from fun α => congrFun h0 α, mul_zero,
      Finset.sum_const_zero, restrictVec, hi, ↓reduceIte, Pi.one_apply] at this
    exact one_ne_zero this.symm
  have hy0 : ∀ i ∈ G, yVec i ≠ 0 := fun i hi h0 => by
    have hiSE : i ∈ SE := hG_eq_SE ▸ hi
    obtain ⟨w, hwE, hwi⟩ := (Finset.mem_filter.mp hiSE).2
    have hzero : ∀ w' ∈ nd.Esub, w' i = 0 := fun w' hw' =>
      Submodule.span_induction (p := fun w' _ => w' i = 0)
        (fun _ hmem => by
          obtain ⟨m, _, y, hy, hm⟩ := hmem
          rw [hm, Pi.mul_apply]
          have := congrArg (fun v => v.val i) (bD.sum_repr ⟨y, hy⟩)
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, show ∀ β, (bD β).val i = 0 from fun β => congrFun h0 β, mul_zero,
            Finset.sum_const_zero] at this
          rw [this.symm, mul_zero])
        rfl (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun _ _ _ h1 => by simp [h1]) hw'
    exact hwi (hzero w hwE)
  -- `ev_i` on `E` pulls back injectively along `μ : Mat_{mG×d} → E` (`E_{α,β} ↦ bM α * bD β`)!
  let μ : Matrix (Fin (finrank K MG)) (Fin (finrank K nd.Dsub)) K →ₗ[K] nd.Esub := {
    toFun := fun A => ⟨∑ α, ∑ β, A α β • ((bM α).val * (bD β).val),
      Submodule.sum_mem _ fun α _ => Submodule.sum_mem _ fun β _ => by
        obtain ⟨m, hm, hmeq⟩ := (bM α).property
        refine Submodule.smul_mem _ _ ?_
        have : (bM α).val * (bD β).val = m * (bD β).val := by
          ext i; simp only [Pi.mul_apply, ← hmeq, restrictLin, LinearMap.coe_mk, AddHom.coe_mk, restrictVec]
          split_ifs with hi
          · rfl
          · rw [hE_supp (bD β).val (nd.Dsub_le_Esub (bD β).property) i (hG_eq_SE ▸ hi), mul_zero, mul_zero]
        rw [this]; exact mul_mem_prodSub hm (bD β).property⟩
    map_add' := fun _ _ => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
    map_smul' := fun _ _ => Subtype.ext (by simp [mul_smul, Finset.smul_sum])
  }
  have hμ_surj : Function.Surjective μ := fun ⟨w, hw⟩ => by
    have : ∃ A : Matrix (Fin (finrank K MG)) (Fin (finrank K nd.Dsub)) K,
        ∑ α, ∑ β, A α β • ((bM α).val * (bD β).val) = w := by
      refine Submodule.span_induction
        (p := fun w _ => ∃ A : Matrix (Fin (finrank K MG)) (Fin (finrank K nd.Dsub)) K,
          ∑ α, ∑ β, A α β • ((bM α).val * (bD β).val) = w) ?_
        ⟨0, by simp⟩
        (fun _ _ _ _ ⟨A₁, h1⟩ ⟨A₂, h2⟩ => ⟨A₁ + A₂, by
          simp [add_smul, Finset.sum_add_distrib, h1, h2]⟩)
        (fun c _ _ ⟨A₁, h1⟩ => ⟨c • A₁, by
          simp [mul_smul, ← Finset.smul_sum, h1]⟩) hw
      rintro _ ⟨m, hm, y, hy, rfl⟩
      have hmG : restrictVec G m ∈ MG := ⟨m, hm, rfl⟩
      refine ⟨Matrix.of fun α β => bM.repr ⟨_, hmG⟩ α * bD.repr ⟨y, hy⟩ β, ?_⟩
      ext i; simp only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      have h1 := congrArg (fun v => v.val i) (bM.sum_repr ⟨_, hmG⟩)
      have h2 := congrArg (fun v => v.val i) (bD.sum_repr ⟨y, hy⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      calc ∑ α, ∑ β, bM.repr ⟨_, hmG⟩ α * bD.repr ⟨y, hy⟩ β * ((bM α).val i * (bD β).val i)
          = (∑ α, bM.repr ⟨_, hmG⟩ α * (bM α).val i) * (∑ β, bD.repr ⟨y, hy⟩ β * (bD β).val i) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun α _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring
        _ = restrictVec G m i * y i := by rw [h1, h2]
        _ = m i * y i := by
              simp only [restrictVec]; split_ifs with hi
              · rfl
              · rw [hE_supp y (nd.Dsub_le_Esub hy) i (hG_eq_SE ▸ hi), mul_zero, mul_zero]
    obtain ⟨A, hA⟩ := this; exact ⟨A, Subtype.ext hA⟩
  -- Pullback `evE i ↦ Mat i` is injective on `span {evE i | i ∈ G}`!
  let evE (i : Fin r) : nd.Esub →ₗ[K] K := {
    toFun := fun w => w.val i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  let pb : (nd.Esub →ₗ[K] K) →ₗ[K] Matrix (Fin (finrank K MG)) (Fin (finrank K nd.Dsub)) K := {
    toFun := fun φ => Matrix.of fun α β => φ ⟨(bM α).val * (bD β).val, by
      obtain ⟨m, hm, hmeq⟩ := (bM α).property
      have : (bM α).val * (bD β).val = m * (bD β).val := by
        ext i; simp only [Pi.mul_apply, ← hmeq, restrictLin, LinearMap.coe_mk, AddHom.coe_mk, restrictVec]
        split_ifs with hi
        · rfl
        · rw [hE_supp (bD β).val (nd.Dsub_le_Esub (bD β).property) i (hG_eq_SE ▸ hi), mul_zero, mul_zero]
      rw [this]; exact mul_mem_prodSub hm (bD β).property⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hpb_inj : Function.Injective pb := fun φ₁ φ₂ h => LinearMap.ext fun w => by
    obtain ⟨A, rfl⟩ := hμ_surj w
    have hval : ∀ φ : nd.Esub →ₗ[K] K, φ (μ A) = ∑ α, ∑ β, A α β * pb φ α β := fun φ => by
      let elem (α : Fin (finrank K MG)) (β : Fin (finrank K nd.Dsub)) : nd.Esub :=
        ⟨(bM α).val * (bD β).val, by
          obtain ⟨m, hm, hmeq⟩ := (bM α).property
          have : (bM α).val * (bD β).val = m * (bD β).val := by
            ext i; simp only [Pi.mul_apply, ← hmeq, restrictLin, LinearMap.coe_mk, AddHom.coe_mk, restrictVec]
            split_ifs with hi
            · rfl
            · rw [hE_supp (bD β).val (nd.Dsub_le_Esub (bD β).property) i (hG_eq_SE ▸ hi), mul_zero, mul_zero]
          rw [this]; exact mul_mem_prodSub hm (bD β).property⟩
      have hμ_eq : μ A = ∑ α, ∑ β, A α β • elem α β :=
        Subtype.ext (by simp [μ, elem])
      rw [hμ_eq, map_sum]
      refine Finset.sum_congr rfl fun α _ => by
        rw [map_sum]; refine Finset.sum_congr rfl fun β _ => by
          rw [map_smul, smul_eq_mul]; rfl
    rw [hval φ₁, hval φ₂, h]
  have hpb_ev : ∀ i : Fin r, pb (evE i) = Mat i := fun i => rfl
  -- Connectedness of `Mat` on `G`!
  have hconn : Rank1Connected Mat G := by
    intro T hTG hTne hRne hbot
    -- `span {evE i | i ∈ T} ⊓ span {evE i | i ∈ G \ T} = ⊥`, so `restrictVec T` preserves `nd.Esub`!
    have hinf_ev : Submodule.span K (evE '' (T : Set (Fin r))) ⊓
        Submodule.span K (evE '' ((G \ T : Finset (Fin r)) : Set (Fin r))) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro φ ⟨h1, h2⟩
      apply hpb_inj
      have hm1 : pb φ ∈ Submodule.span K (Mat '' (T : Set (Fin r))) := by
        have := Submodule.mem_map_of_mem (f := pb) h1
        simpa [Submodule.map_span, Set.image_image, hpb_ev] using this
      have hm2 : pb φ ∈ Submodule.span K (Mat '' ((G \ T : Finset (Fin r)) : Set (Fin r))) := by
        have := Submodule.mem_map_of_mem (f := pb) h2
        simpa [Submodule.map_span, Set.image_image, hpb_ev] using this
      have hm : pb φ ∈ Submodule.span K (Mat '' (T : Set (Fin r))) ⊓
          Submodule.span K (Mat '' ((G \ T : Finset (Fin r)) : Set (Fin r))) := ⟨hm1, hm2⟩
      rw [hbot] at hm; rw [map_zero]; exact hm
    let ST := Submodule.span K (evE '' (T : Set (Fin r)))
    let SR := Submodule.span K (evE '' ((G \ T : Finset (Fin r)) : Set (Fin r)))
    have hsup_top : ST ⊔ SR = ⊤ := by
      rw [← Submodule.span_union, ← Set.image_union,
        show (T : Set (Fin r)) ∪ ((G \ T : Finset (Fin r)) : Set (Fin r)) = (G : Set (Fin r)) by
          ext i; simp only [Set.mem_union, Finset.mem_coe, Finset.mem_sdiff]
          exact ⟨fun h => h.elim (fun ht => hTG ht) And.left,
            fun hi => (em (i ∈ T)).elim Or.inl (fun h => Or.inr ⟨hi, h⟩)⟩]
      by_contra hnt
      let evG : nd.Esub →ₗ[K] (G → K) := {
        toFun := fun w i => w.val i.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      have hevG_inj : Function.Injective evG := fun w₁ w₂ h => Subtype.ext (funext fun i => by
        by_cases hi : i ∈ G
        · exact congrFun h ⟨i, hi⟩
        · rw [hE_supp w₁.val w₁.property i (hG_eq_SE ▸ hi),
              hE_supp w₂.val w₂.property i (hG_eq_SE ▸ hi)])
      -- `evE '' G` separates all of `nd.Esub`, so `span (evE '' G) = ⊤`!
      have hspan_top : Submodule.span K (evE '' (G : Set (Fin r))) = ⊤ := by
        let S0 := Submodule.span K (evE '' (G : Set (Fin r)))
        have hdim_eq : finrank K S0 = finrank K nd.Esub := by
          let bE := Module.finBasis K nd.Esub
          let dualEquiv : (nd.Esub →ₗ[K] K) ≃ₗ[K] (Fin (finrank K nd.Esub) → K) :=
            { toFun := fun φ k => φ (bE k)
              invFun := fun f => bE.constr K f
              left_inv := fun φ => bE.ext fun k => by simp
              right_inv := fun f => funext fun k => by simp
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          let S0' : Submodule K (Fin (finrank K nd.Esub) → K) := S0.map dualEquiv.toLinearMap
          have hS0'_dim : finrank K S0' = finrank K S0 :=
            (dualEquiv.submoduleMap S0).finrank_eq.symm
          have hle : finrank K (S0' →ₗ[K] K) = finrank K S0' :=
            (Module.finBasis K S0').toDualEquiv.symm.finrank_eq
          let evAll : nd.Esub →ₗ[K] (S0' →ₗ[K] K) := {
            toFun := fun w => {
              toFun := fun ψ => (dualEquiv.symm ψ.val) w
              map_add' := fun _ _ => by simp
              map_smul' := fun _ _ => by simp
            }
            map_add' := fun _ _ => LinearMap.ext fun ψ => by dsimp; rw [map_add]
            map_smul' := fun _ _ => LinearMap.ext fun ψ => by dsimp; rw [map_smul, smul_eq_mul]
          }
          have hev_inj : Function.Injective evAll := fun w₁ w₂ h => hevG_inj (by
            ext ⟨i, hi⟩
            have := LinearMap.congr_fun h ⟨dualEquiv (evE i), ⟨evE i, Submodule.subset_span ⟨i, hi, rfl⟩, rfl⟩⟩
            simpa [evAll, evE, evG] using this)
          have hge := LinearMap.finrank_le_finrank_of_injective hev_inj
          rw [hle, hS0'_dim] at hge
          have hle' := Submodule.finrank_le S0
          rw [dualEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin] at hle'
          omega
        exact absurd (Submodule.eq_top_of_finrank_eq
          (by rw [hdim_eq, Module.finrank_linearMap_self K K nd.Esub])) hnt
      exact hnt hspan_top
    have hT_pr : ∀ w ∈ nd.Esub, restrictVec T w ∈ nd.Esub := fun w hw => by
      let eCompl := Submodule.prodEquivOfIsCompl ST SR ⟨disjoint_iff.mpr hinf_ev, codisjoint_iff.mpr hsup_top⟩
      let Λ : (nd.Esub →ₗ[K] K) →ₗ[K] K := {
        toFun := fun φ => (eCompl.symm φ).1.val ⟨w, hw⟩
        map_add' := fun _ _ => by simp [map_add]
        map_smul' := fun _ _ => by simp [map_smul]
      }
      -- `Λ` is evaluation at some `w' ∈ nd.Esub` (since `Esub` is finite-dimensional)!
      let evDouble : nd.Esub →ₗ[K] ((nd.Esub →ₗ[K] K) →ₗ[K] K) := {
        toFun := fun v => { toFun := fun φ => φ v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        map_add' := fun _ _ => LinearMap.ext fun φ => by dsimp; rw [map_add]
        map_smul' := fun _ _ => LinearMap.ext fun φ => by dsimp; rw [map_smul, smul_eq_mul]
      }
      have hev_inj : Function.Injective evDouble := fun v₁ v₂ h => by
        obtain ⟨bE⟩ : Nonempty (Module.Basis (Fin (finrank K nd.Esub)) K nd.Esub) :=
          ⟨Module.finBasis K nd.Esub⟩
        exact bE.equivFun.injective (funext fun k => LinearMap.congr_fun h (bE.coord k))
      have hev_surj : Function.Surjective evDouble :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [Module.finrank_linearMap_self K K, Module.finrank_linearMap_self K K])).mp hev_inj
      obtain ⟨w', hw'⟩ := hev_surj Λ
      have heq_w' : w'.val = restrictVec T w := by
        ext i; simp only [restrictVec]
        by_cases hiT : i ∈ T
        · have hmem : evE i ∈ ST := Submodule.subset_span ⟨i, hiT, rfl⟩
          have hp : (eCompl.symm (evE i)).1 = ⟨evE i, hmem⟩ := by
            have : eCompl.symm (evE i) = (⟨evE i, hmem⟩, 0) := by
              apply eCompl.injective; rw [eCompl.apply_symm_apply]; exact (add_zero _).symm
            rw [this]
          have := LinearMap.congr_fun hw' (evE i)
          simpa [evDouble, Λ, hp, evE, hiT] using this
        · by_cases hiG : i ∈ G
          · have hmem : evE i ∈ SR := Submodule.subset_span ⟨i, Finset.mem_sdiff.mpr ⟨hiG, hiT⟩, rfl⟩
            have hp : (eCompl.symm (evE i)).1 = 0 := by
              have : eCompl.symm (evE i) = (0, ⟨evE i, hmem⟩) := by
                apply eCompl.injective; rw [eCompl.apply_symm_apply]; exact (zero_add _).symm
              rw [this]
            have := LinearMap.congr_fun hw' (evE i)
            simpa [evDouble, Λ, hp, evE, hiT] using this
          · simp [hiT, hE_supp w'.val w'.property i (hG_eq_SE ▸ hiG)]
      rw [← heq_w']; exact w'.property
    have hlt' : T.card < G.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hTG, fun heq => by rw [heq, Finset.sdiff_self] at hRne; exact Finset.not_nonempty_empty hRne⟩)
    exact hGmin T hlt' ⟨hTG.trans hGSE, hTne, hT_pr⟩
  -- Apply `connected_rank1_bound`!
  have hlp := connected_rank1_bound xVec yVec G hGne hx0 hy0 hconn
  -- Compute the three span dimensions: `finrank MG`, `finrank Dsub`, `finrank Esub`!
  have hdim_x : finrank K (Submodule.span K (xVec '' (G : Set (Fin r)))) = finrank K MG := by
    have : Submodule.span K (xVec '' (G : Set (Fin r))) = ⊤ := by
      let SX := Submodule.span K (xVec '' (G : Set (Fin r)))
      by_contra hnt
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin (finrank K MG) → K, v₀ ∉ SX := by
        by_contra h; push Not at h; exact hnt (eq_top_iff.mpr fun x _ => h x)
      obtain ⟨φ, hφ_ker, hφ_ne⟩ := exists_linearForm_sep SX v₀ hv₀
      let m : MG := ∑ α, φ (Pi.single α 1) • bM α
      have hm0 : m = 0 := Subtype.ext (funext fun i => by
        simp only [m, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
        by_cases hi : i ∈ G
        · have h0 := hφ_ker (xVec i) (Submodule.subset_span ⟨i, hi, rfl⟩)
          have hexp : xVec i = ∑ α, xVec i α • Pi.single α (1 : K) := by
            ext α; simp [Finset.sum_apply, Pi.single_apply]
          rw [hexp, map_sum] at h0
          simpa [xVec, map_smul, smul_eq_mul, mul_comm] using h0
        · refine Finset.sum_eq_zero fun α _ => ?_
          obtain ⟨m', _, hm'⟩ := (bM α).property
          simp [← hm', restrictLin, restrictVec, hi])
      have hcoef := Fintype.linearIndependent_iff.mp bM.linearIndependent _ hm0
      apply hφ_ne
      have hexp : v₀ = ∑ α, v₀ α • Pi.single α (1 : K) := by
        ext α; simp [Finset.sum_apply, Pi.single_apply]
      rw [hexp, map_sum]; exact Finset.sum_eq_zero fun α _ => by rw [map_smul, hcoef α, smul_zero]
    rw [this, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hdim_y : finrank K (Submodule.span K (yVec '' (G : Set (Fin r)))) = finrank K nd.Dsub := by
    have : Submodule.span K (yVec '' (G : Set (Fin r))) = ⊤ := by
      let SY := Submodule.span K (yVec '' (G : Set (Fin r)))
      by_contra hnt
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin (finrank K nd.Dsub) → K, v₀ ∉ SY := by
        by_contra h; push Not at h; exact hnt (eq_top_iff.mpr fun x _ => h x)
      obtain ⟨φ, hφ_ker, hφ_ne⟩ := exists_linearForm_sep SY v₀ hv₀
      let y : nd.Dsub := ∑ β, φ (Pi.single β 1) • bD β
      have hy0' : y = 0 := Subtype.ext (funext fun i => by
        by_cases hi : i ∈ G
        · have h0 := hφ_ker (yVec i) (Submodule.subset_span ⟨i, hi, rfl⟩)
          have hexp : yVec i = ∑ β, yVec i β • Pi.single β (1 : K) := by
            ext β; simp [Finset.sum_apply, Pi.single_apply]
          rw [hexp, map_sum] at h0
          simp only [y, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
          simpa [yVec, map_smul, smul_eq_mul, mul_comm] using h0
        · exact hE_supp y.val (nd.Dsub_le_Esub y.property) i (hG_eq_SE ▸ hi))
      have hcoef := Fintype.linearIndependent_iff.mp bD.linearIndependent _ hy0'
      apply hφ_ne
      have hexp : v₀ = ∑ β, v₀ β • Pi.single β (1 : K) := by
        ext β; simp [Finset.sum_apply, Pi.single_apply]
      rw [hexp, map_sum]; exact Finset.sum_eq_zero fun β _ => by rw [map_smul, hcoef β, smul_zero]
    rw [this, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hdim_M : finrank K (Submodule.span K (Mat '' (G : Set (Fin r)))) ≤ finrank K nd.Esub := by
    have hsub : Submodule.span K (Mat '' (G : Set (Fin r))) ≤ LinearMap.range pb :=
      Submodule.span_le.mpr fun _ ⟨i, _, h⟩ => ⟨evE i, h ▸ hpb_ev i⟩
    exact (Submodule.finrank_mono hsub).trans ((LinearMap.finrank_range_le pb).trans
      (by rw [Module.finrank_linearMap_self K K]))
  -- Therefore `finrank MG ≤ 2`!
  have hmG_le2 : finrank K MG ≤ 2 := by
    change finrank K (Submodule.span K (xVec '' (G : Set (Fin r)))) +
      finrank K (Submodule.span K (yVec '' (G : Set (Fin r)))) ≤
      finrank K (Submodule.span K (Mat '' (G : Set (Fin r)))) + 1 at hlp
    omega
  -- Pick `y ∈ D` nonzero on ALL of `G` (union of proper hyperplanes over infinite `K`!)!
  have hex_y : ∃ y : nd.Dsub, ∀ i ∈ G, y.val i ≠ 0 := by
    have hne_i : ∀ i ∈ G, ∃ y : nd.Dsub, y.val i ≠ 0 := fun i hi => by
      by_contra h; push Not at h
      refine hy0 i hi (funext fun β => h (bD β))
    have hstep : ∀ F : Finset (Fin r), (∀ i ∈ F, ∃ y : nd.Dsub, y.val i ≠ 0) →
        ∃ y : nd.Dsub, ∀ i ∈ F, y.val i ≠ 0 := fun F => by
      induction F using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | @insert a F ha ih =>
        intro hF
        obtain ⟨y₁, hy₁⟩ := hF a (Finset.mem_insert_self a F)
        obtain ⟨y₂, hy₂⟩ := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
        let bad : Finset K := (insert a F).biUnion fun i =>
          if y₂.val i = 0 then ∅ else {-y₁.val i / y₂.val i}
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
        refine ⟨y₁ + t • y₂, fun i hi heq => ?_⟩
        have hlin : y₁.val i + t * y₂.val i = 0 := by simpa using heq
        by_cases h2 : y₂.val i = 0
        · rw [h2, mul_zero, add_zero] at hlin
          have : i = a := by
            rcases Finset.mem_insert.mp hi with rfl | hiF
            · rfl
            · exact absurd h2 (hy₂ i hiF)
          subst this; exact hy₁ hlin
        · apply ht
          refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
          simp only [h2, ↓reduceIte, Finset.mem_singleton]
          exact eq_div_of_mul_eq h2 (by linear_combination hlin)
    exact hstep G hne_i
  obtain ⟨y, hy_all⟩ := hex_y
  have hy_ne : y.val ≠ 0 := fun h0 => by
    obtain ⟨i₀, hi₀⟩ := hGne; exact hy_all i₀ hi₀ (congrFun h0 i₀)
  have hsupp_y : (@Finset.filter (Fin r) (fun i => y.val i ≠ 0) (Classical.decPred _) Finset.univ) = G := by
    ext i; rw [@Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    exact ⟨fun hne => by
        by_contra hni; exact hne (hE_supp y.val (nd.Dsub_le_Esub y.property) i (hG_eq_SE ▸ hni)),
      fun hi => hy_all i hi⟩
  -- Apply `column_ruling` to `y`! `dim I = dim (M * y) ≤ dim MG ≤ 2`!
  obtain ⟨I, hI_dim, hI_cols, _⟩ := column_ruling nd y hy_ne
  rw [hsupp_y] at hI_cols
  have hI_le2 : finrank K I ≤ 2 := by
    let mulYLin : (Fin r → K) →ₗ[K] (Fin r → K) := {
      toFun := fun m => m * y.val
      map_add' := fun _ _ => add_mul _ _ _
      map_smul' := fun c m => by ext i; simp [mul_assoc]
    }
    have hle : prodSub nd.Msub (Submodule.span K {y.val}) ≤ MG.map mulYLin :=
      prodSub_le_iff.mpr fun m hm z hz => by
      rw [Submodule.mem_span_singleton] at hz; obtain ⟨c, rfl⟩ := hz
      refine ⟨restrictVec G (c • m), ⟨c • m, nd.Msub.smul_mem c hm, rfl⟩, ?_⟩
      ext i; simp only [mulYLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, restrictVec, Pi.smul_apply, smul_eq_mul]
      split_ifs with hi
      · ring
      · rw [hE_supp y.val (nd.Dsub_le_Esub y.property) i (hG_eq_SE ▸ hi), mul_zero, mul_zero, mul_zero]
    rw [hI_dim]
    exact ((Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)).trans hmG_le2
  have hI_pos : 1 ≤ finrank K I := by
    rw [hI_dim]
    have hmem : y.val ∈ prodSub nd.Msub (Submodule.span K {y.val}) := by
      simpa using mul_mem_prodSub nd.one_mem_Msub (Submodule.subset_span (Set.mem_singleton _))
    exact Module.finrank_pos_iff.mpr ⟨⟨⟨y.val, hmem⟩, 0, fun h => hy_ne (congrArg Subtype.val h)⟩⟩
  -- `E ⊆ N` embeds into `suppTests G`, so `3 ≤ d + 1 = e ≤ finrank (suppTests G)`!
  have hE_le_supp : finrank K nd.Esub ≤ finrank K (suppTests nd.alg G) := by
    let g (w : nd.Esub) : Matrix (Fin 5) (Fin 3) K :=
      Classical.choose (show ∃ C, nd.gammaMap C = w.val from nd.Esub_le_Nsub w.property)
    have hg : ∀ w : nd.Esub, nd.gammaMap (g w) = w.val := fun w =>
      Classical.choose_spec (show ∃ C, nd.gammaMap C = w.val from nd.Esub_le_Nsub w.property)
    let ψ : nd.Esub →ₗ[K] suppTests nd.alg G := {
      toFun := fun w => ⟨g w, fun i hi => by
        have := congrFun (hg w) i
        simpa [NormAlgData.gammaMap, hE_supp w.val w.property i (hG_eq_SE ▸ hi)] using this⟩
      map_add' := fun w₁ w₂ => Subtype.ext (nd.gammaMap_injective (by
        change nd.gammaMap (g (w₁ + w₂)) = nd.gammaMap (g w₁ + g w₂)
        rw [hg (w₁ + w₂), map_add, hg w₁, hg w₂]; rfl))
      map_smul' := fun c w => Subtype.ext (nd.gammaMap_injective (by
        change nd.gammaMap (g (c • w)) = nd.gammaMap (c • g w)
        rw [hg (c • w), map_smul, hg w]; rfl))
    }
    have hψ_inj : Function.Injective ψ := fun w₁ w₂ h => Subtype.ext (by
      have hge : g w₁ = g w₂ := congrArg Subtype.val h
      rw [← hg w₁, ← hg w₂, hge])
    exact LinearMap.finrank_le_finrank_of_injective hψ_inj
  have he_ge3 : 3 ≤ finrank K nd.Esub := by
    have := hgrow1 G hGSE hGne hGpr
    have hD_eq : DOn G = nd.Dsub := Submodule.ext fun y => ⟨And.left, fun hy =>
      ⟨hy, fun i hi => hE_supp y (nd.Dsub_le_Esub hy) i (hG_eq_SE ▸ hi)⟩⟩
    have hE_eq : EOn G = nd.Esub := Submodule.ext fun w => ⟨And.left, fun hw =>
      ⟨hw, fun i hi => hE_supp w hw i (hG_eq_SE ▸ hi)⟩⟩
    have hDG : finrank K (DOn G) = finrank K nd.Dsub := by rw [hD_eq]
    have hEG : finrank K (EOn G) = finrank K nd.Esub := by rw [hE_eq]
    omega
  let GI : Finset (Fin r) := Finset.univ.filter fun i => colsIn nd.alg.U I i
  have hG_sub_GI : G ⊆ GI := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI_cols i hi⟩
  have hsupp_mono : finrank K (suppTests nd.alg G) ≤ finrank K (suppTests nd.alg GI) :=
    Submodule.finrank_mono fun M hM i hi => hM i (fun h => hi (hG_sub_GI h))
  by_cases hI1 : finrank K I = 1
  · have h0 := line_no_test nd hr h245 I hI1 GI (fun i hi => (Finset.mem_filter.mp hi).2)
    omega
  · have hI2 : finrank K I = 2 := by omega
    have h2 := plane_at_most_two nd.alg hr I hI2 GI (fun i hi => (Finset.mem_filter.mp hi).2)
    omega

end MM345
