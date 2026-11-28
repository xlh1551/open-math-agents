import SevenBorderData7
namespace TensorFixedBorder.SevenData7
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false
theorem quotientDigits48 : ∀ i : Fin 16, TensorRadix.smallDigits 67108864 1048576 238 (quotient (48+i.val)) = true := by decide +kernel
end TensorFixedBorder.SevenData7
