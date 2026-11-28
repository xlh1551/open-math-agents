import SevenTable7
namespace TensorModularMinor.SevenFast7
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row5_0 : ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 5 0 k = 2^(rowIndex ((5:Fin 7),(0:Fin 7),k)) := by decide +kernel

theorem row5_1 : ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 5 1 k = 2^(rowIndex ((5:Fin 7),(1:Fin 7),k)) := by decide +kernel

theorem row5_2 : ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 5 2 k = 2^(rowIndex ((5:Fin 7),(2:Fin 7),k)) := by decide +kernel

theorem row5_3 : ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 5 3 k = 2^(rowIndex ((5:Fin 7),(3:Fin 7),k)) := by decide +kernel

end TensorModularMinor.SevenFast7
