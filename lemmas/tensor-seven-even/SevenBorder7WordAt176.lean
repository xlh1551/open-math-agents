import SevenBorderData7
namespace TensorFixedBorder.SevenData7
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false
theorem wordDigits176 : ∀ i : Fin 16, TensorRadix.smallDigits 67108864 32 238 (word (176+i.val)) = true := by decide +kernel
end TensorFixedBorder.SevenData7
