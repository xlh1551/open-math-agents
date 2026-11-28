import SevenBorderPoints18
namespace TensorFixedBorder.SevenData18
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem productAt16 : ∀ i : Fin 8, productCheck (16+i.val) = true := by decide +kernel
end TensorFixedBorder.SevenData18
