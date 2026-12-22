import DahliaExtra

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dahlia_lower_read (H : PeonyLower e d j h u q) (legal : WattlePath d)
    (odd : Odd d) (ku : k≤u) : q%2^k∈dahliaRes k := by
  have mod : d*q ≡ 1 [MOD 2^k] := by
    rw [←H.first]
    have z : 2^u*(2^j-d)^2 ≡ 0 [MOD 2^k] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ ku) _)
    simpa using z.add_right 1
  have hit := ((Nat.mod_modEq q (2^k)).mul_left d).trans mod
  exact mem_union_left _ (mem_image.mpr ⟨_,wattle_all_mem legal k,violet_read H.big odd
    (Nat.mod_lt _ (by positivity : 0<2^k)) hit⟩)

theorem dahlia_upper_read (H : NettleUpper e d f a c h q) (legal : WattlePath d)
    (ku : k≤c-a) : q%2^k∈dahliaRes k := by
  have dl := dvd_mul_of_dvd_left (pow_dvd_pow 2 ku) f
  have dr := dvd_mul_of_dvd_right (pow_dvd_pow 2 (show k≤c by omega)) 2
  have mod : d ≡ q [MOD 2^k] := by
    have eq : (d+2^(c-a)*f)%2^k=(2*2^c+q)%2^k := congrArg (· % 2^k) H.ex
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dl,add_zero,Nat.mod_mod,
      Nat.add_mod (2*2^c),Nat.mod_eq_zero_of_dvd dr,zero_add,Nat.mod_mod] at eq
    exact eq
  have step := (Nat.mod_modEq (d-1) (2^k)).add_right 1
  rw [Nat.sub_add_cancel H.big.le] at step
  exact mem_union_right _ (mem_image.mpr ⟨_,wattle_all_mem legal k,step.trans mod⟩)

theorem dahlia_away (away : e∉dahliaBand M) (hi : e≤200*M) :
    e∉wattleBand M (5*Nat.log 2 M/2) ∧ e∉laurelBand M (dahliaExtra M (Nat.log 2 M)) := by
  unfold dahliaBand at away
  dsimp only at away
  split at away
  · exact False.elim (away (mem_range.mpr (by omega)))
  simpa only [mem_union,not_or] using away

#print axioms dahlia_lower_read
#print axioms dahlia_upper_read
#print axioms dahlia_away

end FiveSeedForest
