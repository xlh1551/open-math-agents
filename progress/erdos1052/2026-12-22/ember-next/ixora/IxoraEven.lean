import IxoraWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem ixora_even (H : HeatherRecord e d j h u v m q k r) : 2∣k := by
  have := H.time
  have := H.far
  have hit := heather_precision H (by omega : 1≤(u+3)/2)
  change (q+e*k)%2=(1+2*r.natAbs^2)%2 at hit
  have := H.eight
  have eq : e*k%2=0 := by omega
  rwa [Nat.mul_mod,H.odd,one_mul,Nat.mod_mod,←Nat.dvd_iff_mod_eq_zero] at eq

theorem ixora_deep (H : HeatherRecord e d j h u v m q k r)
    (exactk : c*k=2*r.natAbs^2) (res : e ≡ c [MOD 2^w]) (wide : w=(Nat.log 2 e+1)/2)
    (qp : 1<q) : 2^(w+1)∣q-1 := by
  have := H.time
  have := H.dist
  have hit := heather_precision H (by omega : w+1≤(u+3)/2)
  have step : e*k ≡ c*k [MOD 2^(w+1)] := by
    obtain ⟨t,eq⟩ := ixora_even H
    rw [eq,←mul_assoc,←mul_assoc,pow_succ]
    exact (res.mul_right' 2).mul_right t
  rw [←exactk] at hit
  have md := Nat.ModEq.add_right_cancel' (c*k) ((step.symm.add_left q).trans hit)
  exact (Nat.modEq_iff_dvd' qp.le).mp md.symm

#print axioms ixora_even
#print axioms ixora_deep

end FiveSeedForest
