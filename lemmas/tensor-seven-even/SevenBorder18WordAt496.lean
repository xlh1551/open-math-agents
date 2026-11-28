import SevenBorderData18
namespace TensorFixedBorder.SevenData18
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false
theorem wordDigits496 : ∀ i : Fin 16, TensorRadix.smallDigits 67108864 32 546 (word (496+i.val)) = true := by decide +kernel
end TensorFixedBorder.SevenData18
