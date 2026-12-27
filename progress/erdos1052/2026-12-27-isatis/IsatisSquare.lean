import IsatisGate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def istSquare (l m q u r R : ℕ) : Bool :=
  (R/2^((q^2+2^(m+2*l)*q+r-2^(u+2)%r)%r))%2 == 1

def istSquares (l m q u : ℕ) : Bool :=
  istSquare l m q u 7 23 && istSquare l m q u 13 5659 &&
  istSquare l m q u 31 303908791 && istSquare l m q u 41 1870503675703

theorem ist_identity (H : IstData e d j h u m q) :
    (2*2^u*(2^j-d)+q)^2+2^(u+2)=q^2+2^(m+2*h)*q := by
  have sc := H.scale
  have sp := H.lower.split
  rw [show m+2*h=j+u+2 by omega,pow_add 2 (j+u),pow_add 2 j u,pow_add 2 u 2]
  nlinarith only [congrArg (4*2^u*·) H.lower.first,congrArg (4*2^u*q*·) H.band.sum]

theorem ist_shift (rp : 0<r) (eq : z^2+y ≡ x [MOD r]) :
    (x+r-y%r)%r=(z%r)^2%r := by
  have lo := Nat.mod_lt y rp
  have hit := ((Nat.mod_modEq z r).pow 2).add (Nat.mod_modEq y r)
  have md : x+r ≡ x [MOD r] := by
    rw [add_comm x r]
    exact Nat.add_modEq_right_iff.mpr (dvd_refl r)
  apply Nat.ModEq.add_right_cancel' (y%r)
  rw [Nat.sub_add_cancel (by omega : y%r≤x+r)]
  exact md.trans (hit.trans eq).symm

theorem ist_square (H : IstData e d j h u m q) (hl : l=h%60)
    (cycle : 2^60 ≡ 1 [MOD r]) (rp : 0<r)
    (mask : ∀ v : Fin r, (R/2^(v.val^2%r))%2=1) :
    istSquare l m q u r R=true := by
  let z := 2*2^u*(2^j-d)+q
  have eq : z^2+2^(u+2) ≡ q^2+2^(m+2*l)*q [MOD r] := by
    unfold z
    rw [ist_identity H]
    have md := ((nym_reduce cycle hl).pow 2).mul_left (2^m)
    rw [←pow_mul,←pow_mul,mul_comm h 2,mul_comm l 2,←pow_add,←pow_add] at md
    exact (md.mul_right q).add_left _
  rw [istSquare,beq_iff_eq,ist_shift rp eq]
  exact mask ⟨z%r,Nat.mod_lt _ rp⟩

theorem ist_squares (H : IstData e d j h u m q) (hl : l=h%60) :
    istSquares l m q u=true := by
  simp only [istSquares,Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> exact ist_square H hl (by decide) (by decide) (by decide +kernel)

#print axioms ist_identity
#print axioms ist_shift
#print axioms ist_square
#print axioms ist_squares

end FiveSeedForest
