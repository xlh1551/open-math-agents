import SevenBorderData11
namespace TensorFixedBorder.SevenData11
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false
theorem quotientDigits336 : ∀ i : Fin 14, TensorRadix.smallDigits 67108864 1048576 350 (quotient (336+i.val)) = true := by decide +kernel
end TensorFixedBorder.SevenData11
