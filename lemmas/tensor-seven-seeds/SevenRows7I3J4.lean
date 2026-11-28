import SevenTable7
namespace TensorModularMinor.SevenFast7
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row3_4 : ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 3 4 k = 2^(rowIndex ((3:Fin 7),(4:Fin 7),k)) := by decide +kernel

theorem row3_5 : ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 3 5 k = 2^(rowIndex ((3:Fin 7),(5:Fin 7),k)) := by decide +kernel

theorem row3_6 : ∀ k : Fin 8,
    packedRowFn 7 7 8 20 x y z word 3 6 k = 2^(rowIndex ((3:Fin 7),(6:Fin 7),k)) := by decide +kernel

end TensorModularMinor.SevenFast7
