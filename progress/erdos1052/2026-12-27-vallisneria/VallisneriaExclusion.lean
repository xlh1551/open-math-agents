import VallisneriaMod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem vls_sum (cap : C≤2^u) (ou : u%2=1) (tt : 1≤t) :
    2^(t/2+(u+3)/2)≤2^t*(1+2^u)+C ∧
      2^t*(1+2^u)+C+2^(t/2+(u+3)/2)≤4*(2^t*2^u) := by
  have ff : 2^(t/2+(u+3)/2)≤2^t*2^u := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have tp : 0<2^t := by positivity
  have td := Nat.le_mul_of_pos_right (2^t) (show 0<2^u by positivity)
  have cd := cap.trans (Nat.le_mul_of_pos_left (2^u) (show 0<2^t by positivity))
  rw [mul_add,mul_one]
  omega

theorem vls_parity (tt : 1≤t) (s u q : ℕ) :
    vlsLeft s t u q≠vlsRight s t u 1 := by
  have dq : 2∣2^t*q := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have da : 2∣2^t*(1+2^u) := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have df : 2∣2^(t/2+(u+3)/2) := dvd_pow_self _ (by omega)
  unfold vlsLeft vlsRight
  split <;> omega

theorem vls_upper (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (res : d%8=1) (legal : Ivy (d-1)) (scale : 2*l+4*bayHeight d=e+u+4)
    (upper : e<2*bayWidth d) : 4*2^u<q := by
  obtain ⟨_,_,large,width,_,near⟩ := quill_facts bad
  rw [←dist] at width
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have gap := hls_distance D free fail upper
  have step : u+2≤l-2 := by unfold elmDistance at dist;omega
  have eq : 2*(l-2)+4*bayHeight d=padicValNat 2 n+u := by omega
  have cap : 2^7<2*(padicValNat 2 n*2^0) := by omega
  obtain ⟨span,room,deep,lim⟩ :=
    uro_room large width dist (fern_candidate D free) fail le_rfl (by omega) cap
      (oncPrior_kalmia_small side fail (by omega))
  obtain ⟨band,_⟩ := lantana_frame side eq legal res near span room deep lim (by decide)
  calc
    4*2^u = 2^(2+u) := by rw [pow_add]; rfl
    _ ≤ 2^(l-2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ < q := (lantana_bound band).1

theorem vls_exclude (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (res : d%8=1) (legal : Ivy (d-1)) (ou : u%2=1) (scale : 2*l+4*bayHeight d=e+u+4)
    (tt : 1≤t) (s : ℕ) : vlsLeft s t u q≠vlsRight s t u C := by
  by_cases low : C=1
  · subst C
    exact vls_parity tt s u q
  have upper : e<2*bayWidth d := by
    rcases side with ⟨rfl,_⟩|⟨_,f,a,_,above⟩
    · exact (low rfl).elim
    have := above.split
    have := above.lt
    omega
  have bound : 4*(2^t*2^u)<2^t*q := by
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (vls_upper bad dist side res legal scale upper) (by positivity)
  have fp : 0<2^(t/2+(u+3)/2) := by positivity
  have top := (vls_sum (kalmia_limit side).2.1 ou tt).2
  unfold vlsLeft vlsRight
  split <;> omega

#print axioms vls_sum
#print axioms vls_parity
#print axioms vls_upper
#print axioms vls_exclude

end FiveSeedForest
