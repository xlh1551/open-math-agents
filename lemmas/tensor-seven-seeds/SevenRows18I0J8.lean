import SevenTable18
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row0_8 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 0 8 k = 2^(rowIndex ((0:Fin 7),(8:Fin 18),k)) := by decide +kernel

theorem row0_9 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 0 9 k = 2^(rowIndex ((0:Fin 7),(9:Fin 18),k)) := by decide +kernel

theorem row0_10 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 0 10 k = 2^(rowIndex ((0:Fin 7),(10:Fin 18),k)) := by decide +kernel

theorem row0_11 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 0 11 k = 2^(rowIndex ((0:Fin 7),(11:Fin 18),k)) := by decide +kernel

end TensorModularMinor.SevenFast18
