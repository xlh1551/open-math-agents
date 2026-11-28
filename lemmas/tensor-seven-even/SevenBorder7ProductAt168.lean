import SevenBorderPoints7
namespace TensorFixedBorder.SevenData7
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem productAt168 : ∀ i : Fin 8, productCheck (168+i.val) = true := by decide +kernel
end TensorFixedBorder.SevenData7
