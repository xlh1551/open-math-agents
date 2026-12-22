import EustomaData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem eust_mod (H : EustData e d f x j h u t m q) (ev : j%2=0)
    (eq : q=2^u+T^2) : T%3=0 := by
  have dp := H.high.big
  have lt := H.high.below
  have dm : d%3=1 := by have := nerine_fifteen H.legal;omega
  have dd : (2^j-d)%3=0 := by have := bell_even ev;omega
  have main := H.high.first
  rw [←H.hu,eq] at main
  have step := congrArg (· % 3) main
  rw [Nat.add_mod,Nat.pow_mod (2^j-d),dd,Nat.mul_mod d,dm,one_mul,Nat.mod_mod,
    Nat.add_mod (2^u),Nat.pow_mod T] at step
  have := Nat.mod_lt T (by decide : 0<3)
  interval_cases T%3 <;> norm_num at step <;> omega

theorem eust_square {R : ℤ} (eq : (q:ℤ)=2^u+(1-2^t*R)^2) :
    ∃ T, q=2^u+T^2 ∧ (T+1=2^t*R.natAbs ∨ 2^t*R.natAbs+1=T) := by
  let z := (2:ℤ)^t*R
  have az : z.natAbs=2^t*R.natAbs := by simp [z,Int.natAbs_mul,Int.natAbs_pow]
  refine ⟨(1-z).natAbs,?_,by omega⟩
  have id : (q:ℤ)=2^u+|(1-z)|^2 := by rw [sq_abs];exact eq
  rw [←Int.natCast_natAbs] at id
  exact_mod_cast id

theorem eust_below (H : EustData e d f x j h u t (2*k) q)
    (sq : q=2^u+T^2) : T<2^k := by
  have top := H.top
  rw [sq,mul_comm 2 k,pow_mul] at top
  exact (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp ((Nat.le_add_left _ _).trans_lt top)

theorem eust_low_factor {K : ℕ} (H : EustData e d f x j h u t (2*k) q)
    (sq : q=2^u+T^2) (low : k≤u) (tr : T%3=0)
    (adj : T+1=2^t*K ∨ 2^t*K+1=T) :
    ∃ v W, t≤v ∧ v+1≤u ∧ Odd W ∧ 2^t*K=2^v*W ∧ 2*(2^t*K)<2^(2*v) := by
  have time := H.time
  have hi := (eust_below H sq).trans_le (Nat.pow_le_pow_right (by decide) low)
  have odd := sweetpea_two (Nat.odd_iff.mpr (show u%2=1 by omega))
  have ks : 2^t*K<2^u := by omega
  have kp : K≠0 := by rintro rfl;rw [mul_zero] at adj;omega
  obtain ⟨w,W,ow,id⟩ := Nat.exists_eq_two_pow_mul_odd kp
  have val : 2^t*K=2^(t+w)*W := by rw [id,pow_add,mul_assoc]
  have one : 1≤W := by have := Nat.odd_iff.mp ow;omega
  have sm := (Nat.le_mul_of_pos_right (2^(t+w)) one).trans_lt (val ▸ ks : 2^(t+w)*W<2^u)
  have vu := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp sm
  refine ⟨t+w,W,by omega,vu,ow,val,?_⟩
  have lim : 2^(u+1)≤2^(2*(t+w)) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at lim
  omega

#print axioms eust_mod
#print axioms eust_square
#print axioms eust_below
#print axioms eust_low_factor

end FiveSeedForest
