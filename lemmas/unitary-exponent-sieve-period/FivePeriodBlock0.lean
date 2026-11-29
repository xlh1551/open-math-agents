import FivePeriodRow
namespace FiveLeafProduct
def periodBlock0 : List (ℕ×ℕ) := [(5,41), (7,29), (13,53), (17,137), (23,1013), (31,8681), (37,149), (41,10169), (43,173), (47,3761), (59,1181), (61,1709), (67,269), (71,569), (73,293), (79,317), (97,389), (101,809), (103,41201), (107,857), (109,5669), (127,509), (139,557), (163,653), (181,9413), (191,3821), (193,773), (199,797), (223,11597), (251,5021), (263,731141), (269,2153)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem periodBlock0_correct : periodBlock0.all periodValid=true := by decide +kernel
end FiveLeafProduct
