import JatrophaSign

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem jtr_prefix (H : IstData e d j h u m q) (fac : e=p^2)
    (bound : t*p≤q-1) (start : 2≤k) (deep : k≤m)
    (scale : 2*m+c=Nat.log 2 e+2*k) (cut : a^2≤2^c*t^2) :
    2^(k+2)*a<(jsnTop d j h k+1)^2 ∧ jsnTop d j h k<2^(k+1) := by
  have fit := deep.trans H.fit
  have pos : e≠0 := by have := H.res;omega
  have step : 2^c*(2^(m-k))^2≤e := by
    rw [←pow_mul,←pow_add,show c+(m-k)*2=Nat.log 2 e by omega]
    exact Nat.pow_log_le_self 2 pos
  have approx : a*2^(m-k)≤t*p := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    rw [mul_pow,mul_pow,←fac]
    exact (Nat.mul_le_mul_right ((2^(m-k))^2) cut).trans
      (by rw [mul_comm (2^c),mul_assoc];exact Nat.mul_le_mul_left (t^2) step)
  have bottom : a≤jsnBottom q m k :=
    (Nat.le_div_iff_mul_le (by positivity : 0<2^(m-k))).mpr (approx.trans bound)
  have min := H.deep
  have hi := (jsn_band H.band start fit deep (by omega)
    (p:=jsnTop d j h k) rfl (n:=jsnBottom q m k) rfl).2
  refine ⟨(Nat.mul_le_mul_left _ bottom).trans_lt hi,?_⟩
  rw [jsnTop,Nat.div_lt_iff_lt_mul (by positivity),pow_succ',mul_assoc,
    ←pow_add,Nat.add_sub_of_le fit]
  exact H.band.high

theorem jtr_trim (H : IstData e d j h u m q) (ik : i≤k) (km : k≤m) :
    jsnTop d j h i=jsnTop d j h k/2^(k-i) := by
  have fit := H.fit
  rw [jsnTop,jsnTop,Nat.div_div_eq_div_mul,←pow_add,
    show j-h-k+(k-i)=j-h-i by omega]

theorem jtr_height_residues (bad : PoppyBad e d)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q) :
    ¬3∣bayHeight d ∧ ¬5∣bayHeight d := by
  have big := H.height
  have hp : 5<bayHeight d := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h
    omega
  obtain ⟨n,S,D,free,rfl,_⟩ := bad
  have prime := (camellia_leaf D free).2.1
  constructor <;> intro dv <;> rcases (Nat.dvd_prime prime).mp dv with a|a <;> omega

theorem jtr_maximal (bad : PoppyBad e d)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q)
    (top : jsnTop d (bayWidth d) (bayHeight d) 4=31) :
    bayHeight d%60=1 ∨ bayHeight d%60=13 := by
  have deep := ist_gap bad H
  have hit := ist_prime bad H rfl (by omega : 4≤m)
  have one := ist_prime bad H rfl (by omega : 1≤m)
  have three := ist_prime bad H rfl (by omega : 3≤m)
  rw [top] at hit
  rw [jtr_trim H (by decide : 1≤4) (by omega),top] at one
  rw [jtr_trim H (by decide : 3≤4) (by omega),top] at three
  have tab : ∀ l : Fin 60, l.val%4=1 → ¬3∣l.val → ¬5∣l.val →
      nymHigh l.val 1 3=true → nymHigh l.val 3 15=true → nymHigh l.val 4 31=true →
      l.val=1 ∨ l.val=13 := by decide +kernel
  have phase := H.phase
  obtain ⟨h3,h5⟩ := jtr_height_residues bad H
  exact tab ⟨bayHeight d%60,by omega⟩ (show bayHeight d%60%4=1 by omega)
    (show ¬3∣bayHeight d%60 by omega) (show ¬5∣bayHeight d%60 by omega) one three hit

theorem jtr_saturated_three (bad : PoppyBad e d)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q)
    (fac : e=p^2) (big : 90*p≤q-1) (tight : 2*m=Nat.log 2 e+13) :
    bayHeight d%60=1 := by
  have deep := ist_gap bad H
  obtain ⟨low,cap⟩ := jtr_prefix H fac big (by decide : 2≤7) (by omega)
    (c:=1) (a:=127) (by omega) (by decide)
  have lo : 254≤jsnTop d (bayWidth d) (bayHeight d) 7 := by
    by_contra! no
    have ub := Nat.pow_le_pow_left (Nat.succ_le_of_lt no) 2
    rw [Nat.succ_eq_add_one] at ub
    omega
  have mid : jsnTop d (bayWidth d) (bayHeight d) 6=127 := by
    rw [jtr_trim H (by decide : 6≤7) (by omega)]
    omega
  have top : jsnTop d (bayWidth d) (bayHeight d) 4=31 := by
    rw [jtr_trim H (by decide : 4≤6) (by omega),mid]
    decide
  rcases jtr_maximal bad H top with eq|eq
  · exact eq
  have hit := ist_prime bad H rfl (by omega : 6≤m)
  rw [mid,eq] at hit
  exact False.elim ((by decide : nymHigh 13 6 127≠true) hit)

theorem jtr_saturated_one (bad : PoppyBad e d)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q)
    (fac : e=p^2) (big : 30*p≤q-1) (tight : 2*m=Nat.log 2 e+10) :
    bayHeight d%60=1 ∨ bayHeight d%60=13 := by
  have deep := ist_gap bad H
  obtain ⟨low,cap⟩ := jtr_prefix H fac big (by decide : 2≤5) (by omega)
    (c:=0) (a:=30) (by omega) (by decide)
  have lo : 61≤jsnTop d (bayWidth d) (bayHeight d) 5 := by
    by_contra! no
    have ub := Nat.pow_le_pow_left (Nat.succ_le_of_lt no) 2
    rw [Nat.succ_eq_add_one] at ub
    omega
  have miss : jsnTop d (bayWidth d) (bayHeight d) 5≠61 := by
    intro eq
    have hit := ist_high bad H rfl (by omega : 5≤m)
    rw [oleHigh,Bool.and_eq_true,eq] at hit
    exact (by decide : endiveDigit (endiveDiff 64 62)≠true) hit.1
  apply jtr_maximal bad H
  rw [jtr_trim H (by decide : 4≤5) (by omega)]
  omega

#print axioms jtr_prefix
#print axioms jtr_trim
#print axioms jtr_height_residues
#print axioms jtr_maximal
#print axioms jtr_saturated_three
#print axioms jtr_saturated_one

end FiveSeedForest
