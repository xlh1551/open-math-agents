import BellflowerMiddle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem bell_signed (bad : PoppyBad e d) (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (time : u=2*v+1) (edge : u≤Nat.log 2 e) (res : (2:ℤ)^(e/2) ≡ R [ZMOD e]) :
    0 < R.natAbs ∧ e%2=1 ∧ q%2=1 ∧ q<e ∧ q ≡ 1+2*((2:ℤ)^v-R).natAbs^2 [MOD e] := by
  have sp := H.lower.split
  have rp : 0 < R.natAbs := by
    by_contra! zero
    have := (freesia_failure bad res (by rw [←Int.natCast_natAbs];omega)).1
    omega
  have sc := H.scale
  have grade := H.grade
  have first := H.lower.first
  have dm := H.eight
  have ev : 2^u%2=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega : u≠0))
  have md := congrArg (· % 2) first
  rw [Nat.add_mod,Nat.mul_mod,ev,zero_mul,Nat.mul_mod d,show d%2=1 by omega,
    one_mul,Nat.mod_mod] at md
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  have odd : Odd E := Nat.odd_iff.mpr (by have : E%6=1 := D.residue;omega)
  have oe := Nat.odd_iff.mp odd
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  have de : d ≡ 1 [MOD E] := ((Nat.modEq_iff_dvd' free.1.le).mpr
    ((dvd_mul_left E 120).trans dv)).symm
  have cap := (Nat.pow_le_pow_right (by decide : 0<2)
    (show m≤Nat.log 2 E by unfold E;omega)).trans (Nat.pow_log_le_self 2 (by omega : E≠0))
  refine ⟨rp,oe,by omega,H.upper.trans_le cap,?_⟩
  have cast : ((1+2*((2:ℤ)^v-R).natAbs^2:ℕ):ℤ)=1+2*(2^v-R)^2 := by
    push_cast
    rw [sq_abs]
  apply Int.natCast_modEq_iff.mp
  rw [cast]
  exact freesia_residue H.lower time odd de res

theorem bell_equal (odd : e%2=1) (oq : q%2=1) (small : q<e)
    (hit : q ≡ 1+2*T^2 [MOD e]) (bound : 1+2*T^2<2*e) : q=1+2*T^2 := by
  have le := hit.le_of_lt_add (by omega)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp hit
  have low : k < 2 := by
    by_contra! bad
    have := Nat.mul_le_mul_left e bad
    omega
  rcases (show k=0 ∨ k=1 by omega) with z|z <;> rw [z] at hk <;> omega

#print axioms bell_signed
#print axioms bell_equal

end FiveSeedForest
