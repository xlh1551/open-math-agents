import XanthorhizaSign

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xrh_ismall (pp : p.Prime) (fac : e=p*r) (rp : 1≤r) (bound : r≤m*(p-1)+t)
    (mb : m<2^(b+1)) (tb : t<2^(b+1)) : Nat.log 2 e≤2*Nat.log 2 p+b+2 := by
  have pos := pp.pos
  have boundr : r≤p*2^(b+1) := bound.trans (uro_shift_r pp rfl mb tb)
  have nz : e≠0 := by rw [fac];positivity
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) p
  have top : e<2^(2*Nat.log 2 p+b+2+1) := calc
    e = p*r := fac
    _ ≤ p*(p*2^(b+1)) := Nat.mul_le_mul_left _ boundr
    _ < 2^(Nat.log 2 p+1)*(2^(Nat.log 2 p+1)*2^(b+1)) :=
      Nat.mul_lt_mul_of_lt_of_le hi (Nat.mul_le_mul_right _ hi.le) (by positivity)
    _ = _ := by rw [←pow_add,←pow_add];congr 1;omega
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow nz top)

def XrhBranch (r L m t u W : ℕ) : Prop :=
  (r=m*L+t ∧ 1≤t ∧ t≤35 ∧ W=u) ∨
  (r+t=m*L ∧ 1≤t ∧ 1≤r ∧ W=u+2*(t-u))

def XrhPeriod (p L b K B : ℕ) : Prop :=
  (L=p-1 ∧ 2*b+1+K=B) ∨
  (∃ D : ℕ, WhgPeriod p D L ∧ D<2^(b+1) ∧ 1≤b ∧ 3*b+1+K=B)

def XrhFamily (B e j p W K : ℕ) : Prop :=
  e<2*j ∧ ∃ r L m t b : ℕ, p.Prime ∧ e=p*r ∧
    m<2^(b+1) ∧ t<2^(b+1) ∧ XrhPeriod p L b K B ∧
    XrhBranch r L m t (elmDistance e (2*j)) W

theorem xrh_log (pp : p.Prime) (fac : e=p*r) (per : XrhPeriod p L b K B)
    (mb : m<2^(b+1)) (tb : t<2^(b+1)) (branch : XrhBranch r L m t u W) :
    Nat.log 2 e≤2*Nat.log 2 p+b+2 := by
  have hr : 1≤r ∧ r≤m*L+t := by
    rcases branch with ⟨shift,tt,_⟩|⟨shift,_,rp,_⟩ <;> omega
  rcases per with ⟨rfl,_⟩|⟨_,period,_⟩
  · exact xrh_ismall pp fac hr.1 hr.2 mb tb
  exact whg_small pp fac period hr.1 hr.2 mb tb

#print axioms xrh_ismall
#print axioms xrh_log

end FiveSeedForest
