import AniseSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_decompose (hr : zephyrOmit g≠0) (hn : n∈Icc 1 X) :
    ∃ s∈Icc 1 X,∃ m∈(zephyrOmit g).divisors,∃ a∈zephyrDivisors X g,s^2*(m*a)=n := by
  obtain ⟨pos,le⟩ := mem_Icc.mp hn
  obtain ⟨b,s,bp,sp,eq,hsq⟩ := Nat.sq_mul_squarefree_of_pos pos
  let m := Nat.gcd b (zephyrOmit g)
  have mb : m∣b := Nat.gcd_dvd_left _ _
  have ms : m∣zephyrOmit g := Nat.gcd_dvd_right _ _
  have recov : m*(b/m)=b := Nat.mul_div_cancel' mb
  have aeq : b/m∣b := ⟨m,Nat.div_mul_cancel mb |>.symm⟩
  have bd : b∣n := eq ▸ dvd_mul_left _ _
  have sd : s∣n := by rw [←eq,pow_two];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have sq := hsq.squarefree_of_dvd aeq
  refine ⟨s,mem_Icc.mpr ⟨sp,(Nat.le_of_dvd pos sd).trans le⟩,
    m,Nat.mem_divisors.mpr ⟨ms,hr⟩,b/m,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero sq.ne_zero,(Nat.le_of_dvd pos (aeq.trans bd)).trans le⟩,
      sq,Nat.coprime_div_gcd_of_squarefree hsq hr⟩,?_⟩
  rw [recov,eq]

#print axioms anise_decompose

end FiveSeedForest
