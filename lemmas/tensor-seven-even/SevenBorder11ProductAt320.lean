import SevenBorderPoints11
namespace TensorFixedBorder.SevenData11
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem productAt320 : ∀ i : Fin 8, productCheck (320+i.val) = true := by decide +kernel
end TensorFixedBorder.SevenData11
