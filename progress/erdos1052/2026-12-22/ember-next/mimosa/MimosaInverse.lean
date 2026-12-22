import MimosaPositive

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem mim_inverse (inv : q*d ≡ 1 [MOD 2^u]) (room : w≤u)
    (md : A*q ≡ 1 [MOD 2^w]) : d ≡ A [MOD 2^w] := by
  have step := (inv.of_dvd (pow_dvd_pow _ room)).mul_left A
  rw [←mul_assoc,mul_one] at step
  simpa only [one_mul] using (md.mul_right d).symm.trans step

theorem mim_quotient (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (inv : q*d ≡ 1 [MOD 2^(e-2*bayWidth d)])
    (ap : 0<A) (size : A≤2^p) (md : A*q ≡ 1 [MOD 2^w]) (le : w≤e-2*bayWidth d) :
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    min (3*w) (u+w)≤3*p+u+g+1 ∧ (u≤6*p+2*g+1 ∨ 4*w<u+g+4*p) := by
  obtain ⟨m,r,H⟩ := sweetpea_data bad side
  have hit := mim_inverse inv le md
  exact ⟨mim_positive H ap size hit le,mim_half H ap size hit⟩

theorem mim_equation (eq : XenonEq e u q k) (room : w≤u) (cut : w≤(u+3)/2) :
    (A*q ≡ 1 [MOD 2^w]) ↔ (1+A*(e*k) ≡ A*3 [MOD 2^w]) := by
  have a : 2^u ≡ 0 [MOD 2^w] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ room)
  have b : 2^((u+3)/2) ≡ 0 [MOD 2^w] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ cut)
  have hit : q+e*k ≡ 3 [MOD 2^w] := by
    rcases eq with ⟨_,f⟩|⟨_,f⟩
    · have aux := ((b.add_right q).add_right (e*k)).symm
      rw [f,zero_add] at aux
      exact aux.trans (a.add_left 3)
    rw [f]
    exact (a.add_left 3).add b
  have sum := hit.mul_left A
  rw [mul_add] at sum
  exact ⟨fun h => (h.symm.add_right _).trans sum,
    fun h => Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (sum.trans h.symm)⟩

#print axioms mim_inverse
#print axioms mim_quotient
#print axioms mim_equation

end FiveSeedForest
