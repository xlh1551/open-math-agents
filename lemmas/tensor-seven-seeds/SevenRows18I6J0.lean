import SevenTable18
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row6_0 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 6 0 k = 2^(rowIndex ((6:Fin 7),(0:Fin 18),k)) := by decide +kernel

theorem row6_1 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 6 1 k = 2^(rowIndex ((6:Fin 7),(1:Fin 18),k)) := by decide +kernel

theorem row6_2 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 6 2 k = 2^(rowIndex ((6:Fin 7),(2:Fin 18),k)) := by decide +kernel

theorem row6_3 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 6 3 k = 2^(rowIndex ((6:Fin 7),(3:Fin 18),k)) := by decide +kernel

end TensorModularMinor.SevenFast18
