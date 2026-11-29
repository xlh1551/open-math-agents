import TenPrimal154Geometry
import TenPrimal154PointAll
import TenPrimal154RowAll
import TenDual154Rank
import TenDual154Remaining
namespace TenPrimal154
open TenDual154 LinearMap
set_option maxHeartbeats 900000
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
theorem one_relation : shared input∈oldSpace := reconstructed pointOK_all valid_all ▸ inside
theorem relation_nonzero : shared input≠0 := @nonzero ⟨0,by decide⟩ ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide +kernel)
theorem exact_shared_gain :
    Module.finrank F ↥(oldSpace ⊔ LinearMap.range shared : Submodule F Ambient)=Module.finrank F oldSpace+161 :=
  le_antisymm (cap_from pointOK_all valid_all relation_nonzero) width154_rank_gain
theorem full_iff_private_rank : oldSpace ⊔ LinearMap.range shared = ⊤ ↔ Module.finrank F oldSpace=238539 :=
  remaining_from exact_shared_gain
end TenPrimal154
#print axioms TenPrimal154.one_relation
#print axioms TenPrimal154.relation_nonzero
#print axioms TenPrimal154.exact_shared_gain
#print axioms TenPrimal154.full_iff_private_rank
