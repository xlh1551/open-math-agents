import HibiscusStrict

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_growth (large : 2≤n) : 64*(n+3)^8<2^(12*n+3) := by
  induction n,large using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    have sz := Nat.pow_le_pow_left (show n+1+3≤(n+3)*2 by omega) 8
    rw [mul_pow] at sz
    rw [show 12*(n+1)+3=12*n+3+12 by omega,pow_add]
    omega

theorem hibiscus_slow (big : 1<q) (up : 0<u)
    (eq : 2^u*elmDistance d (2^j)^2+1=d*q) (disc : q^2≤4*2^u)
    (odd : u%2=1) (fail : (4*j+u)*3≤u^2) :
    j<u ∨ (u≤j ∧ 15≤u ∧ 2*(j-u)≤u) := by
  let n := j/u
  obtain ⟨H,_,hi,bh,_⟩ := fern_terminal up big eq disc
  have le : 2^u≤64*(n+3)^8 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^u)
    have sqbd := Nat.pow_le_pow_left bh 2
    have hbd := Nat.pow_le_pow_left hi 4
    unfold n
    nlinarith only [sqbd,Nat.mul_le_mul_right (H^4) disc,Nat.mul_le_mul_left (4*2^u) hbd]
  have idx : n*u≤j := Nat.div_mul_le_self _ _
  have low : 12*n+3≤u := by
    apply Nat.le_of_mul_le_mul_right _ up
    nlinarith only [idx,fail]
  have lim : n<2 := by
    by_contra! large
    exact (hibiscus_growth large).not_ge
      ((Nat.pow_le_pow_right (by decide : 0<2) low).trans le)
  rcases lt_or_ge j u with early|later
  · exact Or.inl early
  have one : n=1 := by
    have l : 1≤n := (Nat.le_div_iff_mul_le up).mpr (by omega)
    omega
  rw [one] at le low
  have ub : u≤22 := by
    by_contra! no
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 23≤u by omega)
    omega
  have near : 2*(j-u)≤u := by
    by_contra! no
    have too : 3*u<2*j := by omega
    nlinarith only [fail,too,Nat.mul_le_mul_left u (show u≤21 by omega)]
  exact Or.inr ⟨later,low,near⟩

#print axioms hibiscus_growth
#print axioms hibiscus_slow

end FiveSeedForest
