import SevenTable11
namespace TensorModularMinor.SevenFast11
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row1_0 : ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 1 0 k = 2^(rowIndex ((1:Fin 7),(0:Fin 11),k)) := by decide +kernel

theorem row1_1 : ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 1 1 k = 2^(rowIndex ((1:Fin 7),(1:Fin 11),k)) := by decide +kernel

theorem row1_2 : ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 1 2 k = 2^(rowIndex ((1:Fin 7),(2:Fin 11),k)) := by decide +kernel

theorem row1_3 : ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 1 3 k = 2^(rowIndex ((1:Fin 7),(3:Fin 11),k)) := by decide +kernel

end TensorModularMinor.SevenFast11
