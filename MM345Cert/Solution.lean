module

public import MM345Cert.Definitions
public import MM345.Rank39

@[expose] public section

/-!
# Solution: proof of the Challenge `MatMulRank.rank_three_four_five_ge_39`

Transports `MM345.rank_three_four_five_ge_39` (proved over every field `K` using
`YangBounds.C425.n425_rank_ge_final` from `Justus42/matmul-rank-n2m`) across
`tensorRank_eq_yangBounds` into the exact `MatMulRank.tensorRank` statement.
-/

namespace MatMulRank

universe u

section Conversion

variable {K : Type u} [Field K] {n l m r : ℕ}

def BilinearAlgorithm.toYangBounds (alg : BilinearAlgorithm K n l m r) :
    YangBounds.BilinearAlgorithm K n l m r where
  alpha := alg.alpha
  beta := alg.beta
  coeff := alg.coeff
  correct := fun A B => alg.correct A B

def BilinearAlgorithm.ofYangBounds (alg : YangBounds.BilinearAlgorithm K n l m r) :
    BilinearAlgorithm K n l m r where
  alpha := alg.alpha
  beta := alg.beta
  coeff := alg.coeff
  correct := fun A B => alg.correct A B

end Conversion

theorem tensorRank_set_nonempty (K : Type u) [Field K] (n l m : ℕ) :
    {r : ℕ | Nonempty (BilinearAlgorithm K n l m r)}.Nonempty := by
  obtain ⟨alg⟩ := YangBounds.tensorRank_attained (K := K) (n := n) (l := l) (m := m)
  refine ⟨YangBounds.tensorRank K n l m, ?_⟩
  rw [Set.mem_ofPred_eq]
  exact ⟨BilinearAlgorithm.ofYangBounds alg⟩

theorem tensorRank_eq_yangBounds (K : Type u) [Field K] (n l m : ℕ) :
    tensorRank K n l m = YangBounds.tensorRank K n l m := by
  unfold tensorRank
  apply le_antisymm
  · obtain ⟨alg⟩ := YangBounds.tensorRank_attained (K := K) (n := n) (l := l) (m := m)
    apply Nat.sInf_le
    rw [Set.mem_ofPred_eq]
    exact ⟨BilinearAlgorithm.ofYangBounds alg⟩
  · have hmem := Nat.sInf_mem (tensorRank_set_nonempty K n l m)
    rw [Set.mem_ofPred_eq] at hmem
    obtain ⟨alg⟩ := hmem
    exact YangBounds.tensorRank_le (BilinearAlgorithm.toYangBounds alg)

/-- **Lower bound for `⟨3, 4, 5⟩`.** For every field `K`, every bilinear algorithm multiplying
a `3 × 4` matrix by a `4 × 5` matrix over `K` requires at least `39` multiplications:
`39 ≤ R_K(⟨3, 4, 5⟩)`. -/
theorem rank_three_four_five_ge_39 (K : Type u) [Field K] : 39 ≤ tensorRank K 3 4 5 := by
  rw [tensorRank_eq_yangBounds]
  exact MM345.rank_three_four_five_ge_39 K

end MatMulRank
