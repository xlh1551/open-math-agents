import SevenBorderData7
namespace TensorFixedBorder.SevenData7
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false
theorem quotientDigits224 : ∀ i : Fin 14, TensorRadix.smallDigits 67108864 1048576 238 (quotient (224+i.val)) = true := by decide +kernel
end TensorFixedBorder.SevenData7
