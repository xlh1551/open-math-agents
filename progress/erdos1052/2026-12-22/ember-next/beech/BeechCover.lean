import BeechBins

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem beech_scale (pos : 0<y) (small : 8*y<N) (hi : N≤2^w) :
    ∃m≤w,N≤16*(2^m*y) ∧ 8*(2^m*y)<N := by
  have ex : ∃m : ℕ,N≤16*(2^m*y) :=
    ⟨w,by have := Nat.le_mul_of_pos_right (2^w) pos;omega⟩
  let m := Nat.find ex
  have hi' : N≤16*(2^w*y) := by have := Nat.le_mul_of_pos_right (2^w) pos;omega
  refine ⟨m,Nat.find_min' ex hi',Nat.find_spec ex,?_⟩
  by_cases z : m=0
  · simpa [z] using small
  have lt : m-1<Nat.find ex := show m-1<m by omega
  have pre := Nat.find_min ex lt
  rw [show m=m-1+1 by omega,pow_succ]
  nlinarith only [pre]

theorem beech_cover (lo : N≤16*y) (hi : 8*y<N) (X : ℕ) :
    ∃i b : ℕ,i≤16 ∧ 2*N<8*b ∧ 8*b<3*N ∧ X+i*y ≡ b [MOD N] := by
  have np : 0<N := by omega
  have yp : 0<y := by omega
  let t := (N+N/4-X%N)%N
  have tl : t<N := Nat.mod_lt _ np
  have start : X+t ≡ N/4 [MOD N] := by
    calc
      _ ≡ X%N+(N+N/4-X%N) [MOD N] := (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
      _ = N+N/4 := Nat.add_sub_of_le (by have := Nat.mod_lt X np;omega)
      _ ≡ N/4 [MOD N] := Nat.add_modEq_right_iff.mpr (dvd_refl _)
  have rem := Nat.mod_lt t yp
  have cost : t/y<16 := (Nat.div_lt_iff_lt_mul yp).mpr (tl.trans_le lo)
  refine ⟨t/y+1,N/4+(y-t%y),by omega,by omega,by omega,?_⟩
  have eq := Nat.mod_add_div t y
  rw [mul_comm y (t/y)] at eq
  rw [show X+(t/y+1)*y=X+t+(y-t%y) by rw [add_mul,one_mul];omega]
  exact start.add_right _

theorem beech_signed (lo : N≤16*y) (hi : 8*y<N)
    (step : x ≡ y [MOD N] ∨ x+y ≡ 0 [MOD N]) (X : ℕ) :
    ∃i b : ℕ,i≤16 ∧ 2*N<8*b ∧ 8*b<3*N ∧ X+i*x ≡ b [MOD N] := by
  rcases step with pos|neg
  · obtain ⟨i,b,le,s,t,hit⟩ := beech_cover lo hi X
    exact ⟨i,b,le,s,t,((pos.mul_left i).add_left X).trans hit⟩
  obtain ⟨i,b,le,s,t,hit⟩ := beech_cover lo hi (X+2*N-16*y)
  refine ⟨16-i,b,by omega,s,t,?_⟩
  have sum : (16-i)*x+(16-i)*y ≡ 0 [MOD N] := by
    simpa only [mul_add,mul_zero] using neg.mul_left (16-i)
  have eq : X+(16-i)*x+2*N=(X+2*N-16*y+i*y)+((16-i)*x+(16-i)*y) := by
    rw [Nat.sub_mul 16 i y]
    have := Nat.mul_le_mul_right y le
    omega
  calc
    _ ≡ X+(16-i)*x+2*N [MOD N] := (Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)).symm
    _ = _ := eq
    _ ≡ b [MOD N] := by simpa using hit.add sum

#print axioms beech_scale
#print axioms beech_cover
#print axioms beech_signed

end FiveSeedForest
