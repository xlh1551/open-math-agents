import SevenBorderData8
namespace TensorFixedBorder.SevenData8
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false
theorem quotientDigits256 : ∀ i : Fin 10, TensorRadix.smallDigits 67108864 1048576 266 (quotient (256+i.val)) = true := by decide +kernel
end TensorFixedBorder.SevenData8
