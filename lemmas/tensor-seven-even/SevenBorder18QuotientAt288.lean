import SevenBorderData18
namespace TensorFixedBorder.SevenData18
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false
theorem quotientDigits288 : ∀ i : Fin 16, TensorRadix.smallDigits 67108864 1048576 546 (quotient (288+i.val)) = true := by decide +kernel
end TensorFixedBorder.SevenData18
