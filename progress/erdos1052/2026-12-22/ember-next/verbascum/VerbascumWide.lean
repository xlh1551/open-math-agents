import VerbascumZero

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P : ℕ}

theorem vb_wide (D : Waterlily d j h m q) (wm : m=w+2)
    (phase : QmPhase w q) (oq : q%2=1) (sv : q%7≠0)
    (ap : 1≤a) (wide : 2*a<w) (am : A+1=2^(a+1))
    (H : Urena Y X w q P M E) (lo : A*X≤2^a*Y) (run : 2^b*(2^a*Y-A*X)≤X) :
    (a=1 → 2*b≤w) ∧ (a=2 → 2*b≤w+1) ∧
      (w+2<2*b → 4≤a ∧ a%2=0 ∧ q ≡ 3*2^w [MOD 15]) := by
  let U := A^2*2^(w-2*a)
  have pw : (2^a)^2*2^(w-2*a)=2^w := by
    rw [←pow_mul,←pow_add,show a*2+(w-2*a)=w by omega]
  have sc : (2^a)^2*U=1*A^2*2^w := by
    unfold U;rw [mul_left_comm, pw, one_mul]
  obtain ⟨gt,lim⟩ := urena_eight H (by omega) (by decide : 0<1) (by decide) sc lo run
  simp only [one_mul,mul_one] at gt lim
  have diff : elmDistance q U=q-U := by unfold elmDistance;omega
  have high : 8*2^w<2*(q+U) := by
    have two : 2≤2^a := Nat.pow_le_pow_right (by decide : 0<2) ap
    have gap : 3*2^a≤2*A := by rw [pow_succ'] at am;omega
    have sq := Nat.mul_le_mul_right (2^(w-2*a)) (Nat.pow_le_pow_left gap 2)
    have ge : 9*2^w≤4*U := by unfold U;nlinarith only [sq,pw]
    omega
  have take (L : ℕ) (gap : 2*(q+U)≤2^L*(elmDistance q U)^2) : 2*(a+b)≤w+L := by
    rw [diff] at gap
    exact vb_cut (by omega) lim (high.trans_le gap)
  have first (one : a=1) : 2*b≤w := by
    have sc1 : 4*U=9*2^w := by
      rw [one] at am sc
      rw [show A=3 by omega] at sc
      exact sc
    have := take 2 (rh_avoid D phase wm sc1 gt.ne')
    omega
  have second (two : a=2) : 2*b≤w+1 := by
    have sc2 : 16*U=49*2^w := by
      rw [two] at am sc
      rw [show A=7 by omega] at sc
      exact sc
    have := take 5 (scilla_avoid D phase wm (by omega) sc2 gt.ne' sv)
    omega
  refine ⟨first,second,?_⟩
  intro no
  have reg : ¬(a%2=1 ∨ ¬(q ≡ 3*2^w [MOD 15])) := by
    intro good
    have := take (2*(a+1)) (tilia_family D wm oq phase.1 wide am good).le
    omega
  push Not at reg
  exact ⟨by omega,by omega,reg.2⟩

#print axioms vb_wide

end FiveSeedForest
