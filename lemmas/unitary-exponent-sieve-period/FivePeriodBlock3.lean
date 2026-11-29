import FivePeriodRow
namespace FiveLeafProduct
def periodBlock3 : List (ℕ×ℕ) := [(1103,525029), (1109,115337), (1123,4493), (1129,4517), (1151,36833), (1163,37217), (1187,9497), (1223,68489), (1229,9833), (1231,34469), (1249,529577), (1289,10313), (1297,5189), (1301,947129), (1303,67757), (1307,684869), (1327,5309), (1361,157877), (1409,11273), (1423,5693), (1427,713501), (1429,5717), (1439,564089), (1451,133493), (1453,5813), (1471,23537), (1487,11897), (1489,59561), (1493,47777), (1543,6173), (1549,6197), (1567,6269)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem periodBlock3_correct : periodBlock3.all periodValid=true := by decide +kernel
end FiveLeafProduct
