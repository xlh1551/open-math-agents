import FreesiaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem freesia_multiple (large : 524599≤e) (odd : e%2=1)
    (low : Nat.log 2 e≤2*v+1) (hi : 2*v+1≤Nat.log 2 e+2)
    (sm : |r|≤180) (small : q<e) (eight : q%8=1)
    (res : (q:ℤ) ≡ 1+2*(2^v-r)^2 [ZMOD e])
    (ne : (q:ℤ)≠1+2*(2^v-r)^2) :
    Nat.log 2 e<2*v+1 ∧ e%4=1 ∧ r%2=1 ∧ (q:ℤ)+2*e=1+2*(2^v-r)^2 := by
  obtain ⟨bound,tight⟩ := freesia_bound large hi sm
  obtain ⟨k,eq⟩ := Int.modEq_iff_dvd.mp res
  have ep : 0<(e:ℤ) := by omega
  have sp : (q:ℤ)<e := by omega
  have kp : 1≤k := by
    by_contra! non
    rcases lt_or_eq_of_le (show k≤0 by omega) with neg|zero
    · have := mul_le_mul_of_nonneg_left (show k≤-1 by omega) ep.le
      linarith only [eq,this,sp,sq_nonneg ((2:ℤ)^v-r)]
    rw [zero,mul_zero] at eq
    exact ne (by omega)
  have ks : k<6 := by
    by_contra! non
    have := mul_le_mul_of_nonneg_left non ep.le
    linarith only [eq,this,bound,show 0≤(q:ℤ) by omega]
  have log : 19≤Nat.log 2 e := Nat.le_log_of_pow_le (by decide) (by omega)
  have even : (2:ℤ)^v%2=0 := Int.emod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : v≠0))
  have sq := freesia_mod8 ((2:ℤ)^v-r)
  have e8 : (q:ℤ)%8=1 := by exact_mod_cast eight
  have two : k=2 := by
    rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with z|z|z|z|z <;>
      rw [z] at eq <;> omega
  rw [two] at eq
  have near : Nat.log 2 e<2*v+1 := by
    by_contra! rev
    have := tight rev
    omega
  exact ⟨near,by omega,by omega,by omega⟩

#print axioms freesia_multiple

end FiveSeedForest
