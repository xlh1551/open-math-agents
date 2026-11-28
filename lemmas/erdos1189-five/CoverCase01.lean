import CoverTree
namespace Erdos1189.Enumeration
section Certificates
set_option maxRecDepth 32000
set_option maxHeartbeats 30000000
set_option Elab.async false
theorem scan_2_3_4_from_5 : extend 32 12 5 2 [4,3,2] = [[2,3,4,6,12]] := by rfl
end Certificates
end Erdos1189.Enumeration
