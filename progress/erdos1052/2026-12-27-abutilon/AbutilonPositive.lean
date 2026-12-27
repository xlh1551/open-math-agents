import AbutilonForce
import AbutilonEstimate
import AbutilonDominance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem abt_nonzero (op : Odd p) (orr : Odd r) (om : Odd m) (ml : 3≤m)
    (gap : r+t=m*(p-1)) (tt : t+1=2*k) (dd : D=2^k) (mm : M=2^t)
    (ou : u%2=1) (hh : H=2^((u+1)/2)) (alt : C=1 ∨ C=2^u)
    (large : C=2^u → 2*2^u≤q) (small : 16*q^2<2^u*(p*r))
    (eq : M*q+D*H+p*b=M*(1+2^u)+C+p*a) :
    let Y := abtY m D (m*D^2*C:ℕ) (m*D^2*H:ℕ) (abtL m t D C H a b)
    Y≠0 ∧ (C=2^u → m≤2*k → 2*k+1≤u → Y.natAbs≤D^2*(m*D^2*2^u)^m) := by
  intro Y
  have mp : 0 < m := by omega
  have dp : 0 < D := by rw [dd];positivity
  have cp : 0 < C := by
    have two : 2≤2^u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1≤u by omega)
    omega
  rcases lt_or_ge (2*k) m with deep|short
  · have jn : ((m*D^2*C:ℕ):ℤ)≠0 := by positivity
    exact ⟨abt_descend (by omega) dd deep _ _ _ _ rfl jn,fun _ le => (deep.not_ge le).elim⟩
  have four : 4≤D := by
    rw [dd]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2≤k by omega)
  have shift : m*p=r+m+t := by
    have aux : m*(p-1)+m=m*p := by
      rw [←Nat.mul_succ,show (p-1).succ=p by have := op.pos;omega]
    omega
  have upper (cc : C=2^u) (tu : t≤u) :
      0<Y ∧ (2*k+1≤u → Y.natAbs≤D^2*(m*D^2*2^u)^m) := by
    have recd := eq
    rw [cc] at recd
    obtain ⟨bound,sign⟩ := abt_estimate op.pos ml (by omega) short tt tu dd mm hh
      (large cc) small recd
    obtain ⟨pos,cap⟩ := abt_dominance om (by positivity) four bound
    unfold Y
    rw [cc]
    exact ⟨pos,fun high => cap (sign high)⟩
  refine ⟨?_,fun cc _ high => (upper cc (by omega)).2 high⟩
  intro zero
  have hit := abt_zero_mod orr shift tt dd mm eq zero
  obtain ⟨cc,tu⟩ := abt_force tt dd hh alt hit
  exact (upper cc tu).1.ne' zero

#print axioms abt_nonzero

end FiveSeedForest
