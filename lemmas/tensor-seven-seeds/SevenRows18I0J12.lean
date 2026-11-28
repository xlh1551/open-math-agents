import SevenTable18
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row0_12 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 0 12 k = 2^(rowIndex ((0:Fin 7),(12:Fin 18),k)) := by decide +kernel

theorem row0_13 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 0 13 k = 2^(rowIndex ((0:Fin 7),(13:Fin 18),k)) := by decide +kernel

theorem row0_14 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 0 14 k = 2^(rowIndex ((0:Fin 7),(14:Fin 18),k)) := by decide +kernel

theorem row0_15 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 0 15 k = 2^(rowIndex ((0:Fin 7),(15:Fin 18),k)) := by decide +kernel

end TensorModularMinor.SevenFast18
