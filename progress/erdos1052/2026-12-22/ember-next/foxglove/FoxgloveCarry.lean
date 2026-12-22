import FoxgloveQuotient

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S W P : ℕ}

theorem fox_carry (H : FoxShape u x y b S W B)
    (word : Ivy F) (low : 3∣A) (small : A<3*B) (val : F=A+4*B*V) :
    A<2*B ∧ Ivy V ∧ 15∣A := by
  have bp := (fox_sizes H).2.2.2.2
  have fd := Nat.dvd_of_mod_eq_zero (nerine_fifteen word)
  have lt : A<2*B := by
    by_contra! no
    have part : F/2^u=2+4*V := by
      rw [←H.value,show F=A-2*B+B*(2+4*V) by rw [val,mul_add,mul_comm B 2,show B*(4*V)=4*B*V by ring];omega,
        Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt (by omega),zero_add]
    have legal := ixora_zero word (i:=u) (by rw [part];omega)
    rw [part] at legal
    have dd : 3∣2+4*V := by have := nerine_fifteen legal;omega
    have dm := dvd_mul_of_dvd_right dd B
    rw [mul_add,show B*(4*V)=4*B*V by ring] at dm
    have m3 : B%3=2 := by rw [H.value];exact sweetpea_two (Nat.odd_iff.mpr H.odd)
    omega
  have iv : Ivy V := by
    apply lantana_cut word (i:=u+1)
    rw [pow_succ',←H.value,val,show 4*B*V=2*B*(2*V) by ring,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt lt,zero_add]
  have vv := Nat.dvd_of_mod_eq_zero (nerine_fifteen iv)
  rw [val] at fd
  exact ⟨lt,iv,(Nat.dvd_add_iff_left (dvd_mul_of_dvd_right vv (4*B))).mpr fd⟩

theorem fox_parity (H : FoxShape u x y b S W B) (adj : P+W=b ∨ b+W=P)
    (pd : 15∣P) (a1 : A+1=W^2+S*P) (da : 15∣A) :
    x%2=0 ∧ y%2=1 ∧ W^2%15=1 := by
  have dv := dvd_mul_of_dvd_right pd S
  have ws : W^2%15=1 := by omega
  have pw : W^2 ≡ b^2 [MOD 15] := by
    rcases adj with minus|plus
    · exact (show W ≡ b [MOD 15] by unfold Nat.ModEq;omega).pow 2
    · exact (fox_directions (P:=b) (W:=W) (b:=P) (Or.inl plus) 15 pd).symm
  rw [H.base,←pow_mul] at pw
  have md := nerine_cycle (x*2)
  have hit : 2^(x*2%4)%15=1 := by unfold Nat.ModEq at pw;omega
  have even : x%2=0 := by
    by_contra! no
    rw [show x*2%4=2 by omega] at hit
    contradiction
  have := H.odd
  have := H.sum
  exact ⟨even,by omega,ws⟩

#print axioms fox_carry
#print axioms fox_parity

end FiveSeedForest
