import SevenTable18
namespace TensorModularMinor.SevenFast18
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row3_4 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 3 4 k = 2^(rowIndex ((3:Fin 7),(4:Fin 18),k)) := by decide +kernel

theorem row3_5 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 3 5 k = 2^(rowIndex ((3:Fin 7),(5:Fin 18),k)) := by decide +kernel

theorem row3_6 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 3 6 k = 2^(rowIndex ((3:Fin 7),(6:Fin 18),k)) := by decide +kernel

theorem row3_7 : ∀ k : Fin 19,
    packedRowFn 7 18 19 57 x y z word 3 7 k = 2^(rowIndex ((3:Fin 7),(7:Fin 18),k)) := by decide +kernel

end TensorModularMinor.SevenFast18
