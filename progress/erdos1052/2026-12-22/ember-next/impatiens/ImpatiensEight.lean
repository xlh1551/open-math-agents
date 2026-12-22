import ImpatiensGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem imp_eight_lower (time : u=2*t+1) (ev : (2:ℤ)∣R) :
    (1:ℤ)+2*(2^t-R)^2 ≡ 1+2^u [ZMOD 8] := by
  obtain ⟨z,rfl⟩ := ev
  rw [Int.modEq_iff_dvd,time,pow_succ' (2:ℤ) (2*t),mul_comm 2 t,pow_mul]
  exact ⟨2^t*z-z^2,by ring⟩

theorem imp_eight_upper (time : 2*t=u+1) (ev : (2:ℤ)∣R) :
    (2:ℤ)^u+(1-2^t*R)^2 ≡ 1+2^u [ZMOD 8] := by
  obtain ⟨z,rfl⟩ := ev
  obtain ⟨a,ha⟩ : ∃ a, t=a+1 := ⟨t-1,by omega⟩
  rw [Int.modEq_iff_dvd,ha,pow_succ (2:ℤ) a]
  exact ⟨2^a*z-2*(2^a*z)^2,by ring⟩

theorem imp_modulus (bad : PoppyBad e d) (dv : L∣120*e) :
    Odd e ∧ 6≤e ∧ d ≡ 1 [MOD L] := by
  have big := (quill_facts bad).2.2.1
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have oe : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by
    have : padicValNat 2 n%6=1 := D.residue
    omega)
  obtain ⟨_,_,k⟩ := (camellia_residue D free).resolve_left fail.not_ge
  exact ⟨oe,by omega,((Nat.modEq_iff_dvd' free.1.le).mpr (dv.trans k)).symm⟩

#print axioms imp_eight_lower
#print axioms imp_eight_upper
#print axioms imp_modulus

end FiveSeedForest
