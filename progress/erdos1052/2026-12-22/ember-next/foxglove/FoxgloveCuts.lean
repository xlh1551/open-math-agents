import FoxgloveProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S W P Z : ℕ}

theorem fox_cuts (H : FoxShape u x y b S W B) (legal : Ivy (d-1))
    (val : d=1+4*b*Y) (parts : Y=P+b*F) (low : P<2*b)
    (four : 4∣F) : Ivy Y ∧ Ivy F ∧ 15∣P := by
  have iy : Ivy Y := by
    apply lantana_cut legal (i:=x+1)
    rw [val,Nat.add_sub_cancel_left,H.base,pow_succ,show 4*2^x*Y=2^x*2*(2*Y) by ring]
    exact Nat.mul_div_cancel_left _ (by positivity)
  obtain ⟨z,hz⟩ := four
  have word : Ivy F := by
    rw [hz,show 4*z=2*(2*z) by ring]
    apply Ivy.even
    have eq : Y/2^(x+1)=2*z := by
      rw [parts,hz,show b*(4*z)=2^(x+1)*(2*z) by rw [H.base,pow_succ];ring,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by rw [pow_succ',←H.base];exact low),zero_add]
    rw [←eq]
    exact ixora_zero iy (by rw [eq];omega)
  have a := Nat.dvd_of_mod_eq_zero (nerine_fifteen iy)
  have c := Nat.dvd_of_mod_eq_zero (nerine_fifteen word)
  rw [parts] at a
  exact ⟨iy,word,(Nat.dvd_add_iff_left (dvd_mul_of_dvd_right c b)).mpr a⟩

theorem fox_blocks (H : FoxShape u x y b S W B)
    (adj : P+W=b ∨ b+W=P) (defU : U+b=P+b*W^2) (line : Y=U+B*Z)
    (prod : Z+b+3*b*W^2 ≡ P+B [MOD 2*B]) :
    ∃ A F, A+1=W^2+S*P ∧ A<3*B ∧ 4∣F ∧ Y=P+b*F ∧
      F+B*(1+3*W^2) ≡ A+B*S [MOD 2*B*S] := by
  have wp := H.ow.pos
  have ws : 1≤W^2 := by exact (show 0<W^2 by positivity)
  let r := W^2-1
  have r1 : r+1=W^2 := Nat.sub_add_cancel ws
  have rr : 4∣r := by have := nerine_eight H.ow;omega
  obtain ⟨small,_,sd,_,_⟩ := fox_sizes H
  have cap := H.cap
  refine ⟨r+S*P,r+S*Z,by omega,?_,dvd_add rr (dvd_mul_of_dvd_left sd _),?_,?_⟩
  · have sq : W^2<B := by rw [H.full,sq];exact Nat.mul_lt_mul_of_lt_of_lt small (by omega)
    have sp := Nat.mul_lt_mul_of_pos_left (show P<2*b by omega) (by omega : 0<S)
    rw [show S*(2*b)=2*B by rw [H.full];ring] at sp
    omega
  · rw [←r1,mul_add,mul_one] at defU
    rw [line,H.full]
    have au : U=P+b*r := by omega
    rw [au];ring
  · have lift := (prod.mul_right' S).add_left r
    rw [H.full] at lift ⊢
    convert lift using 1 <;> ring

#print axioms fox_cuts
#print axioms fox_blocks

end FiveSeedForest
