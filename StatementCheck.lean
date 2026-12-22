module

public import LeapsInBounds.Statements.MatMulRank
public import AsStated

@[expose] public section

/-!
# Statement check against `LeapsInBounds.MatMulRank.LowerBound`
-/

example : LeapsInBounds.MatMulRank.LowerBound 3 4 5 39 ↔
    ∀ r, LeapsInBounds.MatMulRank.HasDecomposition 3 4 5 r → 39 ≤ r :=
  Iff.rfl

theorem as_stated_345_39 : LeapsInBounds.MatMulRank.LowerBound 3 4 5 39 :=
  MM345.LIB.lowerBound_3_4_5_39
