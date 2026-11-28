import SevenTable11
namespace TensorModularMinor.SevenFast11
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option exponentiation.threshold 4096

theorem row0_4 : ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 0 4 k = 2^(rowIndex ((0:Fin 7),(4:Fin 11),k)) := by decide +kernel

theorem row0_5 : ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 0 5 k = 2^(rowIndex ((0:Fin 7),(5:Fin 11),k)) := by decide +kernel

theorem row0_6 : ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 0 6 k = 2^(rowIndex ((0:Fin 7),(6:Fin 11),k)) := by decide +kernel

theorem row0_7 : ∀ k : Fin 12,
    packedRowFn 7 11 12 33 x y z word 0 7 k = 2^(rowIndex ((0:Fin 7),(7:Fin 11),k)) := by decide +kernel

end TensorModularMinor.SevenFast11
