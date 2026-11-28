import SevenBorderPoints8
namespace TensorFixedBorder.SevenData8
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem productAt224 : ∀ i : Fin 8, productCheck (224+i.val) = true := by decide +kernel
end TensorFixedBorder.SevenData8
