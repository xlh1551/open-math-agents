import SevenBorderData8
namespace TensorFixedBorder.SevenData8
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false
theorem wordDigits0 : ∀ i : Fin 16, TensorRadix.smallDigits 67108864 32 266 (word (0+i.val)) = true := by decide +kernel
end TensorFixedBorder.SevenData8
