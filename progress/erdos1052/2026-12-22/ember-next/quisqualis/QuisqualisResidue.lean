import QuisqualisDouble

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qis_high (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (ph : bayHeight d%60=1) (deep : k≤m) (mem : p∈[7,11,13,31,41]) :
    (pavC d k+1)%p≠0 := by
  have eq := pav_sum bad H deep
  have h := nym_high bad H ph.symm deep
  rw [nymHigh,List.all_eq_true] at h
  have test := h p mem
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,add_comm 1 k] at test
  intro kill
  have rel := (Nat.dvd_of_mod_eq_zero kill).zero_modEq_nat.add_left
    (jsnTop d (bayWidth d) (bayHeight d) k)
  rw [Nat.add_zero,show jsnTop d (bayWidth d) (bayHeight d) k+(pavC d k+1)=2^(k+1) by omega] at rel
  exact test rel

theorem qis_cover (mem : p=11 ∨ p=13)
    (avoid : ∀ i : Fin 12, (2^i.val*c+1)%p≠0) : p∣c := by
  have cover : ∀ y : Fin p, y.val=0 ∨ ∃ i : Fin 12, (2^i.val*y.val+1)%p=0 := by
    rcases mem with rfl|rfl <;> decide +kernel
  have pos : 0<p := by omega
  rcases cover ⟨c%p,Nat.mod_lt c pos⟩ with yes|⟨i,hit⟩
  · exact Nat.dvd_of_mod_eq_zero yes
  have eq := ((Nat.mod_modEq c p).mul_left (2^i.val)).add_right 1
  unfold Nat.ModEq at eq
  exact (avoid i (eq.symm.trans hit)).elim

theorem qis_div (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0)
    (wide : t+11≤2*a+2) (deep : t+11≤m) :
    143∣pavC d t ∧ 143∣pavY d m t := by
  have ph := pav_phase bad H zero (by omega) (by omega)
  have high (p : ℕ) (mem : p=11 ∨ p=13) : p∣pavC d t := by
    apply qis_cover mem
    intro i
    have size := i.isLt
    have forced := (qis_double bad H tp floor cap zero
      (by omega : t+i.val≤2*a+2) (by omega)).2.1
    rw [←forced]
    exact qis_high bad H ph (by omega) (by rcases mem with rfl|rfl <;> simp)
  have low := (qis_double bad H tp floor cap zero wide deep).2.2.2
  have lg := H.large
  have gap := dvd_mul_right (2^11) (pavY d m t)
  unfold pavY at low
  have dv11 := (show Nat.Coprime 11 (2^11) by decide).dvd_of_dvd_mul_left
    (ursinia_gap (p:=11) (k:=11) bad (by decide) (by decide)
      (by omega) (by decide +kernel) low gap)
  have dv13 := (show Nat.Coprime 13 (2^11) by decide).dvd_of_dvd_mul_left
    (ursinia_gap (p:=13) (k:=11) bad (by decide) (by decide)
      (by omega) (by decide +kernel) low gap)
  have cp : Nat.Coprime 11 13 := by decide
  exact ⟨cp.mul_dvd_of_dvd_of_dvd (high 11 (.inl rfl)) (high 13 (.inr rfl)),
    cp.mul_dvd_of_dvd_of_dvd dv11 dv13⟩

#print axioms qis_high
#print axioms qis_cover
#print axioms qis_div

end FiveSeedForest
