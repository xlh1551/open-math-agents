import SevenTable7
namespace TensorModularMinor.SevenFast7
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row6_4 : ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 6 4 k = 2^(rowIndex ((6:Fin 7),(4:Fin 7),k)) := by decide +kernel

theorem row6_5 : ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 6 5 k = 2^(rowIndex ((6:Fin 7),(5:Fin 7),k)) := by decide +kernel

theorem row6_6 : ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 6 6 k = 2^(rowIndex ((6:Fin 7),(6:Fin 7),k)) := by decide +kernel

end TensorModularMinor.SevenFast7
