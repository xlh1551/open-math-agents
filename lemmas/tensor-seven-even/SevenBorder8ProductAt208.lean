import SevenBorderPoints8
namespace TensorFixedBorder.SevenData8
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem productAt208 : ∀ i : Fin 8, productCheck (208+i.val) = true := by decide +kernel
end TensorFixedBorder.SevenData8
