import FiveNoFiveDivisorBillion
namespace FiveNoFive
open Finset

theorem small_divisor_shapes {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (dd : d∣padicValNat 2 n) (lo : d≠1) (n7 : d≠7) (sm : d<100000) :
    (d.Prime ∧ 1777≤d) ∨ ∃p, p.Prime ∧ 1777≤p ∧ d=7*p := by
  have res := D.residue
  have dp := Nat.pos_of_dvd_of_pos dd (show 0<padicValNat 2 n by omega)
  have core (k : ℕ) (large : 1<k) (div : k∣d) (seven : ¬7∣k) : k.Prime ∧ 1777≤k := by
    have pp := Nat.minFac_prime (show k≠1 by omega)
    have dv := Nat.minFac_dvd k
    have lower : 1777≤k.minFac := by
      by_contra! h
      rcases middle_prime_index D pp (dv.trans (div.trans dd)) (by omega) with e|e
      · exact seven (e ▸ dv)
      · omega
    refine ⟨?_,lower.trans (Nat.minFac_le (by omega))⟩
    by_contra np
    have sq := Nat.minFac_sq_le_self (by omega : 0<k) np
    have upper := Nat.le_of_dvd dp div
    have c := Nat.pow_le_pow_left lower 2
    omega
  by_cases exists7 : 7∣d
  · obtain ⟨k,eq⟩ := exists7
    have div : k∣d := eq ▸ dvd_mul_left _ _
    have no : ¬7∣k := fun sev => additionalIndex49 D ((show 49∣d from eq ▸ Nat.mul_dvd_mul_left 7 sev).trans dd)
    have bound := core k (by omega) div no
    exact Or.inr ⟨k,bound.1,bound.2,eq⟩
  · exact Or.inl (core d (by omega) dvd_rfl exists7)

theorem billion_divisor_of_rows {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (dd : d∣padicValNat 2 n) (lower : 1777≤d) (cap : d≤166666666)
    (rows : FiveBinaryBillionGrid.Bound d) : BillionPrimitive n S d := by
  by_contra no
  have low : ∀q∈topLayer d,q≤billionThreshold := by
    intro q qm
    obtain ⟨o,hit,ord,_⟩ := top_profile D dd (by omega) qm
    by_contra! h
    exact no ⟨q,o,h,hit,ord⟩
  obtain ⟨l,length,table⟩ := rows
  have included : topLayer d ⊆ l.toFinset := by
    intro q qm
    obtain ⟨_,_,_,dv,ad⟩ := top_profile D dd (by omega) qm
    obtain ⟨qp,sh,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp qm).1
    have g := qp.two_le
    obtain ⟨k,ek⟩ := dv
    have eq : q=6*d*k+1 := by omega
    have first : 1≤k := by by_contra! h; rw [show k=0 by omega,mul_zero] at eq;omega
    have last : k<999999999/(6*d)+1 := by
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le (by positivity : 0<6*d)).mpr
      rw [Nat.mul_comm,←ek]
      have cut := low q qm
      change q≤1000000000 at cut
      omega
    have slot := table k first last
    apply List.mem_toFinset.mpr
    apply List.contains_iff_mem.mp
    simpa only [FiveBinaryBillionGrid.row,←eq,ad,Nat.mod_eq_zero_of_dvd sh,bne_self_eq_false,
      Bool.not_true,Bool.false_or] using slot
  have card := (card_le_card included).trans ((List.toFinset_card_le l).trans length)
  exact top_product_contradiction D dd (by omega) cap (by omega) low card

end FiveNoFive
#print axioms FiveNoFive.small_divisor_shapes
#print axioms FiveNoFive.billion_divisor_of_rows
