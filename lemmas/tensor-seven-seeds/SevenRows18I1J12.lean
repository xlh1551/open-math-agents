import SevenTable18
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row1_12 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 1 12 k = 2^(rowIndex ((1:Fin 7),(12:Fin 18),k)) := by decide +kernel

theorem row1_13 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 1 13 k = 2^(rowIndex ((1:Fin 7),(13:Fin 18),k)) := by decide +kernel

theorem row1_14 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 1 14 k = 2^(rowIndex ((1:Fin 7),(14:Fin 18),k)) := by decide +kernel

theorem row1_15 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 1 15 k = 2^(rowIndex ((1:Fin 7),(15:Fin 18),k)) := by decide +kernel

end TensorModularMinor.SevenFast18
