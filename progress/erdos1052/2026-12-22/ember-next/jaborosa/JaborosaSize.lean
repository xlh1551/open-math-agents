import IberisPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {J : ℕ}

theorem jb_caps (H : HbTerminal u g q n w m J A C a b T)
    (split : e=2*(n*u+w)+u) (large : 2*g<u) (near : (4*e+u)*g≤3*u^2)
    (mid : u≤4*m) (size : F=J+2*((n+1)*g)) :
    F≤u+2*m ∧ F+4*m+2≤3*u := by
  have up : 0<u := by omega
  subst F
  constructor
  · apply Nat.le_of_mul_le_mul_right _ up
    have eg := congrArg (· *g) split
    have mg := Nat.mul_le_mul_right g mid
    have mu := Nat.mul_le_mul_right u mid
    have mixed : 8*m*g+u^2≤4*m*u+2*g*u := by
      have z := Nat.mul_le_mul_left (4*m-u) large.le
      have left := Nat.mul_le_mul_right (2*g) mid
      rw [Nat.sub_mul,Nat.sub_mul] at z
      have v : 4*m*(2*g)+u*u≤4*m*u+u*(2*g) := by omega
      nlinarith only [v]
    rcases H.side with ⟨eq,h⟩|⟨eq,h⟩
    · subst w J
      nlinarith only [eg,near,mg,mu,Nat.zero_le (u*g)]
    subst J
    have hit := congrArg (· *g) eq
    nlinarith only [hit,eg,mixed,near,Nat.zero_le (u*g)]
  apply Nat.le_of_mul_le_mul_right _ up
  have cap := (hb_table H split).2.2.2 mid
  nlinarith only [near,cap]

theorem jb_size (H : HbTerminal u g q n w m J A C a b T)
    (size : F=J+2*((n+1)*g)) : 2^u*(T*a^2)^2<2^F := by
  have fit : 2^m*T<2^(A+C) := by
    rw [←H.raw.link,pow_add]
    nlinarith only [H.raw.ap,Nat.zero_le b,Nat.mul_le_mul (show a+1≤_ from H.xa) (show b+1≤_ from H.zb)]
  have t := Nat.pow_lt_pow_left fit (by decide : (2:ℕ)≠0)
  have x := Nat.pow_lt_pow_left H.xa (by decide : (4:ℕ)≠0)
  have h := Nat.mul_lt_mul_of_lt_of_lt t x
  have eq : (A+C)*2+A*4+u=F+m*2 := by have := H.total;have := H.grade;omega
  suffices goal : 2^u*(T*a^2)^2*2^(m*2)<2^F*2^(m*2) from Nat.lt_of_mul_lt_mul_right goal
  calc
    _ = (2^m*T)^2*a^4*2^u := by rw [pow_mul];ring
    _ < (2^(A+C))^2*(2^A)^4*2^u := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add,eq,pow_add 2 F]

#print axioms jb_caps
#print axioms jb_size

end FiveSeedForest
