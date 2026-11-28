import SevenTable18
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row1_16 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 1 16 k = 2^(rowIndex ((1:Fin 7),(16:Fin 18),k)) := by decide +kernel

theorem row1_17 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 1 17 k = 2^(rowIndex ((1:Fin 7),(17:Fin 18),k)) := by decide +kernel

end TensorModularMinor.SevenFast18
