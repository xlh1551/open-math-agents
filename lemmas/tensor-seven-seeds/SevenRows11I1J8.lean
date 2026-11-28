import SevenTable11
namespace TensorModularMinor.SevenFast11
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row1_8 : ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 1 8 k = 2^(rowIndex ((1:Fin 7),(8:Fin 11),k)) := by decide +kernel

theorem row1_9 : ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 1 9 k = 2^(rowIndex ((1:Fin 7),(9:Fin 11),k)) := by decide +kernel

theorem row1_10 : ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 1 10 k = 2^(rowIndex ((1:Fin 7),(10:Fin 11),k)) := by decide +kernel

end TensorModularMinor.SevenFast11
