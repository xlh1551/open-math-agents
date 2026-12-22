import GardeniaLabels

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_phase (hbig : 7≤h) (odd : Odd h) (pr : (4*2^h-7).Prime) :
    h%4=1 := by
  have := Nat.odd_iff.mp odd
  by_contra bad
  have eq : (2:ℕ)^h ≡ 3 [MOD 5] := by
    calc
      _ = 2^(3+4*(h/4)) := by rw [show 3+4*(h/4)=h by omega]
      _ ≡ 2^3 [MOD 5] := by
        rw [pow_add,pow_mul]
        simpa only [one_pow,mul_one] using (((by decide : (2:ℕ)^4 ≡ 1 [MOD 5]).pow (h/4)).mul_left (2^3))
      _ ≡ 3 [MOD 5] := by decide
  change 2^h%5=3%5 at eq
  have := Nat.pow_le_pow_right (by decide : 0<2) hbig
  have := pr.eq_one_or_self_of_dvd 5 (by omega)
  omega

theorem gardenia_low_edge (F : NettleForest) (mm : m∈F.nodes) (least : ∀x∈F.nodes,m≤x)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dv : F.value∣2^e+1)
    (single : ∀p∈F.leaves,p=m) (lo : 2*F.width≤e) (eq : e+1=4*F.cost m) :
    (2*2^F.cost m-3).Prime ∧ (4*2^F.cost m-7).Prime ∧
      (7≤F.cost m → F.cost m%4=1) := by
  have edge := (fern_edge F mm least prime odd dv lo).2.1 eq
  obtain ⟨one,two⟩ := gardenia_parents F mm least single odd dv lo edge
  obtain ⟨leaf,_,oh⟩ := nettle_leaf F (nettle_least F mm least)
  have second := prime _ two
  rw [show 4*m-3=4*2^F.cost m-7 by omega] at second
  exact ⟨by rw [show 2*2^F.cost m-3=2*m-1 by omega];exact prime _ one,
    second,fun big => gardenia_phase big oh second⟩

#print axioms gardenia_phase
#print axioms gardenia_low_edge

end FiveSeedForest
