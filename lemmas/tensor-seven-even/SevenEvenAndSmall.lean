import TensorSevenThreshold
import SevenVerified7
import SevenBorderVerified7
import SevenVerified8
import SevenBorderVerified8
import SevenVerified11
import SevenBorderVerified11
import SevenVerified18
import SevenBorderVerified18
namespace TensorSevenGrowth
open CriticalTensor
theorem even_and_small (m : ℕ) (hm : 7≤m) (hrange : m%2=0 ∨ m<39) : Spans 7 m (m+1) (7*m*(m+1) ⌈/⌉ (2*m+6)) :=
  early_or_even
    TensorModularMinor.SevenFast7.spans
    TensorFixedBorder.SevenData7.rect
    TensorModularMinor.SevenFast8.spans
    TensorFixedBorder.SevenData8.rect
    TensorModularMinor.SevenFast11.spans
    TensorFixedBorder.SevenData11.rect
    TensorModularMinor.SevenFast18.spans
    TensorFixedBorder.SevenData18.rect m hm hrange
theorem even_and_small_threshold (m r : ℕ) (hm : 7≤m) (hrange : m%2=0 ∨ m<39) :
    Spans 7 m (m+1) r ↔ 7*m*(m+1) ⌈/⌉ (2*m+6) ≤ r :=
  threshold_of_hit hm (even_and_small m hm hrange)
#print axioms even_and_small
#print axioms even_and_small_threshold
end TensorSevenGrowth
