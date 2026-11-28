import SevenTable18
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row1_4 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 1 4 k = 2^(rowIndex ((1:Fin 7),(4:Fin 18),k)) := by decide +kernel

theorem row1_5 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 1 5 k = 2^(rowIndex ((1:Fin 7),(5:Fin 18),k)) := by decide +kernel

theorem row1_6 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 1 6 k = 2^(rowIndex ((1:Fin 7),(6:Fin 18),k)) := by decide +kernel

theorem row1_7 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 1 7 k = 2^(rowIndex ((1:Fin 7),(7:Fin 18),k)) := by decide +kernel

end TensorModularMinor.SevenFast18
