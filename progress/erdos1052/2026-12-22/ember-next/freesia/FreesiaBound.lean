import FreesiaHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem freesia_bound (large : 524599≤e) (hi : 2*v+1≤Nat.log 2 e+2)
    (sm : |r|≤180) :
    (1:ℤ)+2*(2^v-r)^2<6*e ∧
      (2*v+1≤Nat.log 2 e → (1:ℤ)+2*(2^v-r)^2<2*e) := by
  obtain ⟨lo,up⟩ := abs_le.mp sm
  have pos : (0:ℤ)≤2^v := by positivity
  have aux : ((2:ℤ)^v-r)^2≤(2^v+180)^2 := by nlinarith
  by_cases l : v≤9
  · have bd : (2:ℤ)^v≤512 := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) l
    have : (1:ℤ)+2*(2^v-r)^2≤957729 := by nlinarith only [bd,aux,pos]
    omega
  have big : (1024:ℤ)≤2^v := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 10≤v by omega)
  have strict : (1:ℤ)+2*(2^v-r)^2<3*(2^v)^2 := by nlinarith only [big,aux]
  have log := Nat.pow_log_le_self 2 (show e≠0 by omega)
  constructor
  · have lim := (Nat.pow_le_pow_right (by decide : 0<2) hi).trans
      (by rw [pow_add];exact Nat.mul_le_mul_right (2^2) log : 2^(Nat.log 2 e+2)≤e*2^2)
    have cast : (2:ℤ)^(2*v+1)≤(e:ℤ)*2^2 := by exact_mod_cast lim
    rw [pow_succ,mul_comm 2 v,pow_mul] at cast
    linarith only [strict,cast]
  intro tight
  have lim := (Nat.pow_le_pow_right (by decide : 0<2) tight).trans log
  have cast : (2:ℤ)^(2*v+1)≤(e:ℤ) := by exact_mod_cast lim
  rw [pow_succ,mul_comm 2 v,pow_mul] at cast
  linarith only [strict,cast,sq_nonneg ((2:ℤ)^v)]

theorem freesia_mod8 (y : ℤ) : y^2%4=0 ∨ (y^2%4=1 ∧ y%2=1) := by
  have h : y^2%4=y%4*(y%4)%4 := by rw [sq,Int.mul_emod]
  rcases (show y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 by omega) with z|z|z|z <;>
    rw [z] at h <;> omega

#print axioms freesia_bound
#print axioms freesia_mod8

end FiveSeedForest
