import SevenTable18
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row3_12 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 3 12 k = 2^(rowIndex ((3:Fin 7),(12:Fin 18),k)) := by decide +kernel

theorem row3_13 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 3 13 k = 2^(rowIndex ((3:Fin 7),(13:Fin 18),k)) := by decide +kernel

theorem row3_14 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 3 14 k = 2^(rowIndex ((3:Fin 7),(14:Fin 18),k)) := by decide +kernel

theorem row3_15 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 3 15 k = 2^(rowIndex ((3:Fin 7),(15:Fin 18),k)) := by decide +kernel

end TensorModularMinor.SevenFast18
