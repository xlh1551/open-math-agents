import YamThird

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem yam_compare (wp : 0<W) (zp : 0<z) (close : z^4≤W)
    (sum : N+z^2=8*W^2+4*W*z) (bv : B=2*W*N+z^3) :
    0<B ∧ (B-1)^2*W<(16*W^3)^2*(W+z) ∧ (16*W^3)^2*(W+z)<B^2*W := by
  have zs := (Nat.pow_le_pow_right zp (by decide : 2≤4)).trans close
  have zl : z≤W := (show z≤z^2 by rw [sq];exact Nat.le_mul_of_pos_right _ zp).trans zs
  have nl : 8*W^2≤N := by nlinarith
  have bl : 16*W^3≤B := by nlinarith only [Nat.mul_le_mul_left (2*W) nl,bv,Nat.zero_le (z^3)]
  have bp : 0<B := lt_of_lt_of_le (by positivity) bl
  have eq := yam_third sum bv
  have lo : 4*W^2*z^5<W*(20*W^2*z^4+z^6) := by
    nlinarith only [Nat.mul_le_mul_left (4*W^2*z^4) zl,show 0<W^3*z^4 by positivity,
      Nat.zero_le (W*z^6)]
  have hi : 20*W^2*z^4+z^6<2*B-1 := by
    have aux : z^6≤W^2 := by rw [show (6:ℕ)=4+2 by decide,pow_add,sq W];exact Nat.mul_le_mul close zs
    have w3 : 1≤W^3 := Nat.one_le_pow _ _ wp
    have w2 := Nat.pow_le_pow_right wp (by decide : 2≤3)
    have cap := Nat.mul_le_mul_left (20*W^2) close
    rw [mul_assoc 20 (W^2) W,←pow_succ,show (2:ℕ)+1=3 by rfl] at cap
    omega
  refine ⟨bp,?_,by rw [mul_comm (B^2) W];omega⟩
  have sq : (B-1)^2+2*B=B^2+1 := by
    have a : B-1+1=B := Nat.sub_add_cancel bp
    nlinarith only [a,congrArg (fun x : ℕ => x^2) a]
  have sub : 20*W^2*z^4+z^6+1<2*B := by omega
  nlinarith only [eq,congrArg (W*·) sq,Nat.mul_lt_mul_of_pos_left sub wp,
    Nat.zero_le (4*W^2*z^5)]

#print axioms yam_compare

end FiveSeedForest
