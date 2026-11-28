import SevenBorderData8
namespace TensorFixedBorder.SevenData8
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false
theorem wordDigits128 : ∀ i : Fin 16, TensorRadix.smallDigits 67108864 32 266 (word (128+i.val)) = true := by decide +kernel
end TensorFixedBorder.SevenData8
