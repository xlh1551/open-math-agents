import XanthorhizaMod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem xrh_upper (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (res : d%8=1) (legal : Ivy (d-1)) (scale : 2*l+4*bayHeight d=e+u+4)
    (upper : e<2*bayWidth d) : 2^36*2^u<q := by
  obtain ⟨_,_,large,width,_,near⟩ := quill_facts bad
  rw [←dist] at width
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have gap := hls_distance D free fail upper
  have step : u+36≤l-2 := by unfold elmDistance at dist;omega
  have eq : 2*(l-2)+4*bayHeight d=padicValNat 2 n+u := by omega
  have cap : 2^7<2*(padicValNat 2 n*2^0) := by omega
  obtain ⟨span,room,deep,lim⟩ :=
    uro_room large width dist (fern_candidate D free) fail le_rfl (by omega) cap
      (oncPrior_kalmia_small side fail (by omega))
  obtain ⟨band,_⟩ := lantana_frame side eq legal res near span room deep lim (by decide)
  rw [←pow_add]
  exact (Nat.pow_le_pow_right (by decide) (show 36+u≤l-2 by omega)).trans_lt (lantana_bound band).1

theorem xrh_sum (endpt : i=0 ∨ k=0) (cap : k≤u+35) :
    2^((i+k)/2+1)≤2^i*(1+2^u)+2^k ∧
    2^i*(1+2^u)+2^k+2^((i+k)/2+1)≤2^i*(2^36*2^u) := by
  have hp : 0<2^i := by positivity
  have up : 0<2^u := by positivity
  have le := Nat.le_mul_of_pos_right (2^i) up
  rw [mul_add,mul_one]
  constructor
  · rcases endpt with rfl|rfl
    · by_cases eq : k=0
      · subst k
        omega
      have small : 2^((0+k)/2+1)≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    by_cases eq : i=0
    · subst i
      omega
    have small : 2^((i+0)/2+1)≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have kv : 2^k≤2^35*(2^i*2^u) := by
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ff : 2^((i+k)/2+1)≤2^18*(2^i*2^u) := by
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_left_comm (2^i) (2^36)]
  omega

theorem xrh_exclude (large : 2^36*2^u<q) (endpt : i=0 ∨ k=0) (cap : k≤u+35)
    (s : ℕ) : xrhRight s i k u<xrhLeft s i k q ∧
      xrhLeft s i k q≤xrhRight s i k u+2^i*q := by
  obtain ⟨ff,top⟩ := xrh_sum endpt cap
  have bound := top.trans_lt (Nat.mul_lt_mul_of_pos_left large (show 0<2^i by positivity))
  have fp : 0<2^((i+k)/2) := by positivity
  unfold xrhLeft xrhRight
  split <;> omega

#print axioms xrh_upper
#print axioms xrh_sum
#print axioms xrh_exclude

end FiveSeedForest
