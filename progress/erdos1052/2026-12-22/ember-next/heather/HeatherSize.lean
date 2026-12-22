import GorseFraction

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem heather_size (sm : |r|≤180) (large : 10≤v) (time : u=2*v+1) :
    9*(2:ℤ)^u≤16*(1+2*(2^v-r)^2) ∧ 1+2*(2^v-r)^2<2*(2:ℤ)^u := by
  obtain ⟨lo,hi⟩ := abs_le.mp sm
  have big : (1024:ℤ)≤2^v := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) large
  have low : 3*(2:ℤ)^v≤4*(2^v-r) := by omega
  have high : 4*((2:ℤ)^v-r)≤5*2^v := by omega
  have pos : 0≤(2:ℤ)^v-r := by omega
  have pw : (2:ℤ)^u=2*(2^v)^2 := by rw [time,pow_succ',mul_comm 2 v,pow_mul]
  constructor
  · nlinarith only [pw,pow_le_pow_left₀ (by positivity) low 2]
  nlinarith only [pw,big,pow_le_pow_left₀ (by positivity) high 2]

theorem heather_cap (H : FreesiaWitness e d j h u v m q r) (wide : Nat.log 2 e<u) :
    10≤v ∧ 128*q<2^u := by
  have log : 19≤Nat.log 2 e := Nat.le_log_of_pow_le (by decide)
    (by have := H.large;omega)
  have := H.time
  have := H.cap
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (show m+7≤u by omega)
  rw [pow_add] at bound
  have := H.upper
  omega

theorem heather_exists (H : FreesiaWitness e d j h u v m q r) (wide : Nat.log 2 e<u) :
    ∃ k : ℕ, (q:ℤ)+e*k=1+2*(2^v-r)^2 ∧ 2^u<2*(e*k) ∧ e*k<2*2^u := by
  obtain ⟨large,top⟩ := heather_cap H wide
  obtain ⟨lo,hi⟩ := heather_size H.sm large H.time
  obtain ⟨z,eq⟩ := Int.modEq_iff_dvd.mp H.val
  have lim : 128*(q:ℤ)<2^u := by exact_mod_cast top
  have pos : 0≤z := by
    by_contra! neg
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℤ)≤e) neg.le
    linarith only [this,lo,lim,eq,show 0≤(q:ℤ) by omega]
  refine ⟨z.toNat,by rw [Int.toNat_of_nonneg pos];omega,?_,?_⟩
  · have : (2:ℤ)^u<2*((e:ℤ)*z.toNat) := by
      rw [Int.toNat_of_nonneg pos]
      linarith only [eq,lo,lim,show 0≤(q:ℤ) by omega]
    exact_mod_cast this
  have : (e:ℤ)*z.toNat<2*2^u := by rw [Int.toNat_of_nonneg pos];omega
  exact_mod_cast this

#print axioms heather_size
#print axioms heather_cap
#print axioms heather_exists

end FiveSeedForest
