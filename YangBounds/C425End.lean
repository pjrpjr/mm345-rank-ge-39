module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.A425
public import YangBounds.C425Satz

@[expose] public section

/-!
# `⟨4,2,5⟩`: the end theorem without hypotheses

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the bound `32 ≤ R_K(⟨4,2,5⟩)` without hypotheses, used in
`PlusOneFamilySolution.lean` for the case `⟨4,2,5⟩`. Needed for the end theorems
`yang_plus_one_all`, `plus_one_bundle`, `rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425/C425End.lean`. Declarations that no end theorem needs were
removed in the clean-up round; sources, plans, tasks and stage names below refer to that origin.

Stage E4 (`A425.lean`) gives `SatzA425` and the end theorem with `SatzC425` as the only
hypothesis (`A425.n425_rank_ge_of_C`); stage E2 (`C425Satz.lean`) gives `SatzC425`
(`C425.satzC425_holds`). Together: `32 ≤ R_K(⟨4,2,5⟩)` over every field, without hypotheses.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace C425

universe u

/-- **`32 ≤ R_K(⟨4,2,5⟩)` over every field**, without hypotheses. -/
theorem n425_rank_ge_final (K : Type u) [Field K] : 32 ≤ tensorRank K 4 2 5 :=
  A425.n425_rank_ge_of_C satzC425_holds K

end C425
end YangBounds

#print axioms YangBounds.C425.n425_rank_ge_final
