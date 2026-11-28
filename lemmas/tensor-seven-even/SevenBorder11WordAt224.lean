import SevenBorderData11
namespace TensorFixedBorder.SevenData11
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false
theorem wordDigits224 : ∀ i : Fin 16, TensorRadix.smallDigits 67108864 32 350 (word (224+i.val)) = true := by decide +kernel
end TensorFixedBorder.SevenData11
