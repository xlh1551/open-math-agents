import SevenBorderPoints7
namespace TensorFixedBorder.SevenData7
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem productAt176 : ∀ i : Fin 8, productCheck (176+i.val) = true := by decide +kernel
end TensorFixedBorder.SevenData7
