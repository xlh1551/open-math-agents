import AspenPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem aspen_linear (eq : 2^r=1+H) (sqz : N∣H^2*z)
    (link : b+i*(H*z) ≡ z [MOD N]) : 2^(r*i)*b ≡ z [MOD N] := by
  have same : H*b ≡ H*z [MOD N] := by
    calc
      _ ≡ H*b+i*(H^2*z) [MOD N] := (Nat.add_modEq_left_iff.mpr
        (dvd_mul_of_dvd_right sqz i)).symm
      _ = H*(b+i*(H*z)) := by ring
      _ ≡ H*z [MOD N] := link.mul_left _
  have sqb : N∣H^2*b := by
    have c := same.mul_left H
    rw [←mul_assoc,←mul_assoc,←sq] at c
    exact Nat.modEq_zero_iff_dvd.mp (c.trans (Nat.modEq_zero_iff_dvd.mpr sqz))
  obtain ⟨w,step⟩ := hazel_binomial H i
  rw [pow_mul,eq,step]
  calc
    _ = b+i*(H*b)+(H^2*b)*w := by ring
    _ ≡ b+i*(H*b) [MOD N] := Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left sqb _)
    _ ≡ b+i*(H*z) [MOD N] := (same.mul_left _).add_left _
    _ ≡ z [MOD N] := link

theorem aspen_transfer (odd : Odd N) (link : N*y=x+2^l*z) (M : ℕ) :
    N∣M*x ↔ N∣M*z := by
  have dv : N∣M*x+2^l*(M*z) := by
    rw [show M*x+2^l*(M*z)=M*(x+2^l*z) by ring,←link]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  constructor
  · intro hit
    exact ((Nat.coprime_two_right.mpr odd).pow_right l).dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_right hit).mpr dv)
  intro hit
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hit (2^l))).mpr dv

theorem aspen_block (odd : Odd q) (eq : N=q^n) (pos : 0<D) (step : 2^r=1+H)
    (miss : ¬N∣q*H*x) (hit : N∣D*H*x) (sqx : N∣H^2*x)
    (cap : 8*x<2^l) (le : 3≤l)
    (all : ∀i : ℕ,i<D → N*f ≡ x [MOD 2^(l+r*i)]) :
    ∃b v : ℕ,f ≡ b [MOD 8*2^v] ∧ 2*2^v≤b ∧ b<3*2^v := by
  have od : Odd N := by rw [eq];exact odd.pow
  have np : 0<N := by have := Nat.odd_iff.mp od;omega
  have first : N*f ≡ x [MOD 2^l] := by simpa using all 0 pos
  obtain ⟨z,_,link⟩ := hazel_remainder np first (by omega)
  have trans := aspen_transfer od link
  obtain ⟨g,d,t,gp,nine,dc,nd,hz,cop⟩ :=
    aspen_period odd eq pos (mt (trans (q*H)).mpr miss) ((trans (D*H)).mp hit)
  obtain ⟨i,b,il,lo,hi,cong⟩ := aspen_interval gp nine nd hz cop
  have shift := aspen_linear step ((trans (H^2)).mp sqx) cong
  have high := cap.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right l (r*i)))
  obtain ⟨y,yn,next⟩ := hazel_remainder np (all i (il.trans_le dc)) (by omega)
  have same := hazel_shift od link next yn shift (by omega)
  subst y
  refine ⟨f%2^(l+r*i),l+r*i-3,?_,hazel_interval np next lo hi high (by omega)⟩
  rw [show 8=2^3 by decide,←pow_add,Nat.add_sub_of_le (by omega : 3≤l+r*i)]
  simp [Nat.ModEq]

#print axioms aspen_linear
#print axioms aspen_transfer
#print axioms aspen_block

end FiveSeedForest
