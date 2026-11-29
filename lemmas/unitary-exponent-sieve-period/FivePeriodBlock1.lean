import FivePeriodRow
namespace FiveLeafProduct
def periodBlock1 : List (ℕ×ℕ) := [(277,1109), (293,5861), (307,1229), (311,6221), (313,42569), (331,589181), (337,5393), (347,2777), (349,763613), (373,1493), (389,17117), (397,11117), (401,3209), (409,1637), (419,53633), (431,91373), (433,1733), (449,3593), (461,14753), (487,1949), (491,3929), (499,1997), (503,10061), (509,4073), (521,16673), (523,8369), (563,51797), (569,257189), (577,2309), (599,4793), (617,86381), (619,2477)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem periodBlock1_correct : periodBlock1.all periodValid=true := by decide +kernel
end FiveLeafProduct
