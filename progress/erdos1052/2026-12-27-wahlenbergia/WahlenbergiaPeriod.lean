import VallisneriaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def WhgPeriod (p D L : ℕ) : Prop :=
  Odd D ∧ Even L ∧ p=2*D*L+1 ∧ 2^L ≡ 1 [MOD p]

theorem whg_half (pp : p.Prime) (res : p%8=1) : WhgPeriod p 1 (p/2) := by
  refine ⟨Nat.odd_iff.mpr rfl,Nat.even_iff.mpr (by omega),by omega,?_⟩
  rcases istPrior_jade_sign pp (Nat.odd_iff.mpr (by omega)) with ⟨_,sig⟩|⟨no,_⟩
  · exact sig
  omega

theorem whg_span (fac : e=p*r) (per : WhgPeriod p D L) (m : ℕ) :
    ∃ N : ℕ, e+m*L=2*N+r ∧ 2^(2*N) ≡ 1 [MOD p] := by
  obtain ⟨_,el,shape,period⟩ := per
  obtain ⟨N,eq⟩ := el.mul_right (2*D*r+m)
  have split : L*(2*D*r+m)=2*N := by omega
  refine ⟨N,?_,?_⟩
  · rw [←split,fac,shape]
    ring
  rw [←split,pow_mul]
  simpa only [one_pow] using period.pow (2*D*r+m)

theorem whg_power (pp : p.Prime) (period : 2^(2*N) ≡ 1 [MOD p]) :
    2^N ≡ 1 [MOD p] ∨ 2^N+1 ≡ 0 [MOD p] := by
  let : Fact p.Prime := ⟨pp⟩
  rw [mul_comm 2 N,pow_mul] at period
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr period
  push_cast at eq
  rcases sq_eq_one_iff.mp eq with sig|sig
  · left
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact sig
  right
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [sig,neg_add_cancel]

theorem whg_small (pp : p.Prime) (fac : e=p*r) (per : WhgPeriod p D L)
    (rp : 1≤r) (bound : r≤m*L+t) (mb : m<2^(b+1)) (tb : t<2^(b+1)) :
    Nat.log 2 e≤2*Nat.log 2 p+b+2 := by
  have pos := pp.pos
  have le : L+1≤p := by
    have odd := Nat.odd_iff.mp per.1
    rw [per.2.2.1]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left L (by omega)) 1
  have boundr : r≤p*2^(b+1) := calc
    r ≤ m*L+t := bound
    _ ≤ 2^(b+1)*L+2^(b+1) := Nat.add_le_add (Nat.mul_le_mul_right _ mb.le) tb.le
    _ = (L+1)*2^(b+1) := by ring
    _ ≤ p*2^(b+1) := Nat.mul_le_mul_right _ le
  have nz : e≠0 := by rw [fac];positivity
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) p
  have top : e<2^(2*Nat.log 2 p+b+2+1) := calc
    e = p*r := fac
    _ ≤ p*(p*2^(b+1)) := Nat.mul_le_mul_left _ boundr
    _ < 2^(Nat.log 2 p+1)*(2^(Nat.log 2 p+1)*2^(b+1)) :=
      Nat.mul_lt_mul_of_lt_of_le hi (Nat.mul_le_mul_right _ hi.le) (by positivity)
    _ = _ := by rw [←pow_add,←pow_add];congr 1;omega
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow nz top)

#print axioms whg_half
#print axioms whg_span
#print axioms whg_power
#print axioms whg_small

end FiveSeedForest
