import BeechCover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem beech_move (step : 2^r=1+H) (sqz : N∣H^2*z) (m i k : ℕ) :
    2^(m+r*(k*i))*z ≡ 2^m*z+i*(2^m*(k*(H*z))) [MOD N] := by
  obtain ⟨y,eq⟩ := hazel_binomial H (k*i)
  rw [pow_add,pow_mul,step,eq]
  rw [show 2^m*(1+k*i*H+H^2*y)*z=
    (2^m*z+i*(2^m*(k*(H*z))))+2^m*y*(H^2*z) by ring]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right sqz _)

theorem beech_walk (np : 0<N) (hi : N≤2^w) (step : 2^r=1+H)
    (sqz : N∣H^2*z) (period : ∀k : ℕ,0<k → k≤8 → ¬N∣k*(H*z)) :
    ∃s b : ℕ,s≤w+128*r ∧ 2*N<8*b ∧ 8*b<3*N ∧ 2^s*z ≡ b [MOD N] := by
  obtain ⟨k,y,le,yp,small,sign⟩ := beech_short np period
  obtain ⟨m,ml,low,high⟩ := beech_scale yp small hi
  have next : 2^m*(k*(H*z)) ≡ 2^m*y [MOD N] ∨ 2^m*(k*(H*z))+2^m*y ≡ 0 [MOD N] := by
    rcases sign with pos|neg
    · exact Or.inl (pos.mul_left _)
    right
    simpa only [mul_add,mul_zero] using neg.mul_left (2^m)
  obtain ⟨i,b,il,lo,up,hit⟩ := beech_signed low high next (2^m*z)
  have cost : k*i≤128 := Nat.mul_le_mul le il
  refine ⟨m+r*(k*i),b,?_,lo,up,(beech_move step sqz m i k).trans hit⟩
  rw [mul_comm r]
  exact Nat.add_le_add ml (Nat.mul_le_mul_right _ cost)

theorem beech_descend (odd : Odd N) (start : N*(f%2^l)=x+2^l*z)
    (next : N*(f%2^k)=x+2^k*y) (yn : y<N)
    (sum : k+s=l) (hit : 2^s*z ≡ b [MOD N]) (bn : b<N) : b=y := by
  have first : x+2^l*z ≡ 0 [MOD N] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [←start];exact dvd_mul_right _ _)
  have second : x+2^k*y ≡ 0 [MOD N] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [←next];exact dvd_mul_right _ _)
  have link := Nat.ModEq.add_left_cancel' x (first.trans second.symm)
  rw [←sum,pow_add,mul_assoc] at link
  have cop := Nat.coprime_two_right.mpr odd
  have h := Nat.ModEq.cancel_left_of_coprime (cop.pow_right k) link
  exact (hit.symm.trans h).eq_of_lt_of_lt bn yn

theorem beech_block (odd : Odd N) (hi : N≤2^w) (step : 2^r=1+H)
    (sqx : N∣H^2*x) (period : ∀k : ℕ,0<k → k≤8 → ¬N∣k*(H*x))
    (cap : 8*x<2^l) (le : 3≤l)
    (all : ∀i : ℕ,l≤ i → i≤l+w+128*r → N*f ≡ x [MOD 2^i]) :
    ∃b v : ℕ,f ≡ b [MOD 8*2^v] ∧ 2*2^v≤b ∧ b<3*2^v := by
  have np : 0<N := by have := Nat.odd_iff.mp odd;omega
  have high := cap.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : l≤l+w+128*r))
  obtain ⟨z,_,link⟩ := hazel_remainder np (all _ (by omega) le_rfl) (by omega)
  have tr := aspen_transfer odd link
  have good : ∀k : ℕ,0<k → k≤8 → ¬N∣k*(H*z) := by
    intro k kp kl
    rw [←mul_assoc,←tr,mul_assoc]
    exact period k kp kl
  obtain ⟨s,b,sl,lo,up,hit⟩ := beech_walk np hi step ((tr (H^2)).mp sqx) good
  let i := l+w+128*r-s
  have il : l≤ i := by unfold i;omega
  have small := cap.trans_le (Nat.pow_le_pow_right (by decide : 0<2) il)
  obtain ⟨y,yn,next⟩ := hazel_remainder np (all i il (by unfold i;omega)) (by omega)
  have same := beech_descend odd link next yn (by unfold i;omega : i+s=l+w+128*r) hit (by omega)
  subst y
  refine ⟨f%2^i,i-3,?_,hazel_interval np next lo up small (by omega)⟩
  rw [show 8=2^3 by decide,←pow_add,Nat.add_sub_of_le (by omega : 3≤ i)]
  simp [Nat.ModEq]

#print axioms beech_move
#print axioms beech_walk
#print axioms beech_descend
#print axioms beech_block

end FiveSeedForest
