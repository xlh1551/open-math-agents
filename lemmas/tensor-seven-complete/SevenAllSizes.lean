import TensorSevenThreshold
import SevenVerified7
import SevenBorderVerified7
import SevenVerified8
import SevenBorderVerified8
import SevenVerified11
import SevenBorderVerified11
import SevenVerified18
import SevenBorderVerified18
import SevenTernary39Verified
import SevenBorderVerified39
namespace TensorSevenGrowth
open CriticalTensor
theorem all_sizes (m : ℕ) (hm : 7≤m) : Spans 7 m (m+1) (7*m*(m+1) ⌈/⌉ (2*m+6)) :=
  seven_of_certificates
    TensorModularMinor.SevenFast7.spans
    TensorFixedBorder.SevenData7.rect
    TensorModularMinor.SevenFast8.spans
    TensorFixedBorder.SevenData8.rect
    TensorModularMinor.SevenFast11.spans
    TensorFixedBorder.SevenData11.rect
    TensorModularMinor.SevenFast18.spans
    TensorFixedBorder.SevenData18.rect
    TensorTernary.S39.spans
    TensorFixedBorder.SevenData39.rect m hm
theorem all_sizes_threshold (m r : ℕ) (hm : 7≤m) :
    Spans 7 m (m+1) r ↔ 7*m*(m+1) ⌈/⌉ (2*m+6) ≤ r :=
  threshold_of_hit hm (all_sizes m hm)
#print axioms all_sizes
#print axioms all_sizes_threshold
end TensorSevenGrowth
