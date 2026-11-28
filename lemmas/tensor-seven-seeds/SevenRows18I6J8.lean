import SevenTable18
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row6_8 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 6 8 k = 2^(rowIndex ((6:Fin 7),(8:Fin 18),k)) := by decide +kernel

theorem row6_9 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 6 9 k = 2^(rowIndex ((6:Fin 7),(9:Fin 18),k)) := by decide +kernel

theorem row6_10 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 6 10 k = 2^(rowIndex ((6:Fin 7),(10:Fin 18),k)) := by decide +kernel

theorem row6_11 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 6 11 k = 2^(rowIndex ((6:Fin 7),(11:Fin 18),k)) := by decide +kernel

end TensorModularMinor.SevenFast18
