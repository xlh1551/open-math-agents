import DaphneSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dph_first {P : ℕ} (ap : 4≤A) (short : 2*P≤A)
    (S : DphSquare P (4*A^3) (dphF A) (dphG A) b v) :
    v≤b ∧ b≤v+1 := by
  obtain ⟨ef,_,gp,fg⟩ := dph_error ap
  constructor
  · have cost : 0*(4*A^3)+dphG A*(b+1)≤P*dphF A := by
      rw [zero_mul,zero_add,mul_comm P]
      exact Nat.mul_le_mul fg S.bound
    exact dph_lower S cost
  apply dph_upper S gp
  have lim : dphF A≤5*A^2 := by omega
  nlinarith only [Nat.mul_le_mul short lim,Nat.zero_le (A^3)]

theorem dph_last (ap : 4≤A) (short : 8*(b+1)≤4*A)
    (S : DphSquare (4*A) (4*A^3) (dphF A) (dphG A) b v) :
    v+4≤b ∧ b≤v+5 := by
  obtain ⟨ef,eg,gp,_⟩ := dph_error ap
  constructor
  · apply dph_lower S
    have budget : 8*(4*(4*A^3))+(4*A)*dphG A≤8*((4*A)*dphF A) := by
      nlinarith only [congrArg (A*·) ef,congrArg (A*·) eg,
        Nat.mul_le_mul_left (A^2) ap,Nat.zero_le (A^2),Nat.zero_le A]
    nlinarith only [budget,Nat.mul_le_mul_left (dphG A) short]
  apply dph_upper S gp
  have lim : dphF A≤5*A^2 := by omega
  nlinarith only [Nat.mul_le_mul_left (4*A) lim]

theorem dph_narrow (R : BtlRun e d u g m t f x q a) (ip : i≤a-1)
    (deep : 3*a+2+i≤m) :
    dphV q m a i≤dphB d a i ∧ dphB d a i≤dphV q m a i+1 := by
  have tp := R.tp
  have lb := R.lb
  have ap : 4≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤a)
  have sh : 2*2^i≤2^a := by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact dph_first ap sh (dph_frame R deep)

theorem dph_wide (R : BtlRun e d u g m t f x q a) (deep : 4*a+4≤m)
    (base : dphB d a 3=0) :
    dphV q m a (a+2)+4≤dphB d a (a+2) ∧ dphB d a (a+2)≤dphV q m a (a+2)+5 := by
  have tp := R.tp
  have lb := R.lb
  have ap : 4≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤a)
  have fit : 3*a+2+(a+2)≤m := by omega
  have sh := dph_small R fit base (by omega)
  have S := dph_frame R fit
  have power : 2^(a+2)=4*2^a := by rw [pow_add,mul_comm,show (2:ℕ)^2=4 by decide]
  rw [power] at sh S
  exact dph_last ap sh S

#print axioms dph_first
#print axioms dph_last
#print axioms dph_narrow
#print axioms dph_wide

end FiveSeedForest
