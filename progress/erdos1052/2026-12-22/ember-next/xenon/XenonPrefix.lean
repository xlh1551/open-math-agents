import XenonRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xenon_quotient (W : XenonWitness e d j h u q k) (le : w≤(u+3)/2) :
    q+e*k ≡ 3 [MOD 2^w] := by
  have far := W.far
  have hb := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (show w≤u by omega))
  have hv := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 le)
  rcases W.eq with ⟨_,a⟩|⟨_,a⟩
  · have ht := (hv.add_right (q+e*k)).symm
    rw [zero_add,←add_assoc,a] at ht
    exact ht.trans (by simpa only [add_zero] using hb.add_left 3)
  rw [a]
  simpa only [add_zero] using (hb.add_left 3).add hv

theorem xenon_prefix (W : XenonWitness e d j h u q k) (le : w≤(u+3)/2) :
    ∃ z∈ivyBase (w+3), z%8=0 ∧ 3*(z+1) ≡ 1+(z+1)*(e*k) [MOD 2^w] := by
  have far := W.far
  have dp := W.lower.big
  have md := (xenon_quotient W le).symm.mul_left d
  rw [mul_add,mul_comm d 3] at md
  have inv := (iris_inverse W.lower).of_dvd (pow_dvd_pow 2 (show w≤u by omega))
  rw [mul_comm q d] at inv
  have main := md.trans (inv.add_right (d*(e*k)))
  refine ⟨(d-1)%2^(w+3),ivy_base (wattle_ivy W.path) _,?_,?_⟩
  · change (d-1)%2^(w+3)%2^3=0
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : 3≤w+3))]
    have := W.dv
    have : 120∣d-1 := dvd_trans (dvd_mul_right _ _) this
    omega
  have r : (d-1)%2^(w+3) ≡ d-1 [MOD 2^w] := by
    unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : w≤w+3))]
  have a := r.add_right 1
  rw [Nat.sub_add_cancel (by omega : 1≤d)] at a
  exact ((a.mul_left 3).trans main).trans ((a.mul_right (e*k)).add_left 1).symm

#print axioms xenon_quotient
#print axioms xenon_prefix

end FiveSeedForest
