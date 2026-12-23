import RuelliaSecond

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rll_shape {C S : ℕ → ℕ} (h : Rll C S l) (ip : 1 ≤ i) (il : i≤l) :
    C i+1=2^i ∨ ∃ r, 5≤r ∧ r ≤ i ∧ r%4=1 ∧ C i+2^(i-r)+1=2^i := by
  induction i,ip using Nat.le_induction with
  | base => left;rw [h.first];decide
  | succ i ip ih =>
    have ii : i≤l := by omega
    rcases ih ii with eq|⟨r,r5,ri,rp,eq⟩
    · rcases (h.step i il).1 with even|odd
      · have z := (pav_double (h.digits i ii) (h.digits _ il) even).1
        have md := rll_pow i
        refine Or.inr ⟨i+1,by omega,le_rfl,by omega,?_⟩
        rw [Nat.sub_self,pow_zero,pow_succ']
        omega
      · left
        rw [pow_succ']
        omega
    · rcases (h.step i il).1 with even|odd
      · exact (rll_second h il r5 ri rp eq even).elim
      refine Or.inr ⟨r,r5,by omega,rp,?_⟩
      rw [show i+1-r=i-r+1 by omega,pow_succ' 2 (i-r),pow_succ' 2 i]
      omega

theorem rll_bounds (form : C+A+1=N) (size : D+2*A=N)
    (lo : (2*C+rllBit C)^2<4*N*(s+2)) (term : N*(s+1)<(C+1)^2)
    (bot : N*H≤A^2) (top : A^2<N*(H+1)) :
    D+H≤s+3 ∧ (C%15≠0 → D+H≤s+2) ∧ s+1≤D+H ∧ (A^2=N*H → s+2≤D+H) := by
  have eq := rll_expand form size
  have ex : (C+1)^2=N*D+A^2 := by
    simpa only [mul_zero,zero_mul,add_zero] using
      rll_expand (show C+1+A+0=N by omega) size
  have weak := rll_weak lo
  have big := Nat.pow_le_pow_left (show A≤A+1 by omega) 2
  rw [ex] at term
  refine ⟨?_,?_,?_,?_⟩
  · have z : N*(D+H)<N*(s+4) := by nlinarith only [eq,weak,big,bot]
    have := Nat.lt_of_mul_lt_mul_left z
    omega
  · intro nz
    rw [rllBit,if_neg nz] at lo
    have aux : 4*N*(D+H)<4*N*(s+3) := by
      nlinarith only [lo,bot,form,eq,Nat.zero_le A]
    have := Nat.lt_of_mul_lt_mul_left aux
    omega
  · have z : N*(s+1)<N*(D+H+1) := by nlinarith only [term,top]
    have := Nat.lt_of_mul_lt_mul_left z
    omega
  · intro sq
    rw [sq,←mul_add] at term
    have := Nat.lt_of_mul_lt_mul_left term
    omega

theorem rll_perfect (form : C+A+1=N) (size : D+2*A=N) (sq : A^2=N*H)
    (value : s+2=D+H) : N*(s+2)=(C+1)^2 := by
  have ex := rll_expand (show C+1+A+0=N by omega) size
  rw [value,mul_add]
  simpa only [mul_zero,zero_mul,add_zero,sq] using ex.symm

#print axioms rll_shape
#print axioms rll_bounds
#print axioms rll_perfect

end FiveSeedForest
