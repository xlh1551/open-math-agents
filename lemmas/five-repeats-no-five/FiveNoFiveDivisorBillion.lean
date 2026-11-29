import FiveNoFiveDivisorScale
namespace FiveNoFive
open Finset

def BillionPrimitive (n : ℕ) (S : Finset ℕ) (d : ℕ) : Prop :=
  ∃q∈ordinary n S, billionThreshold<q ∧ q∣2^(padicValNat 2 n)+1 ∧ orderOf (2:ZMod q)=2*d

theorem top_profile {n d q : ℕ} {S : Finset ℕ} (D : Data n S) (dd : d∣padicValNat 2 n)
    (hi : 3<d) (member : q∈topLayer d) :
    q∈ordinary n S ∧ q∣2^(padicValNat 2 n)+1 ∧ orderOf (2:ZMod q)=2*d ∧
    6*d∣q-1 ∧ FiveBinaryBillionGrid.admissible q=true := by
  have res := D.residue
  have od : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  obtain ⟨qm,eq⟩ := mem_filter.mp member
  obtain ⟨qp,qv,_⟩ := Nat.mem_primeFactors.mp qm
  have hit := qv.trans (binary_lift D dd)
  have q2 : q≠2 := by rintro rfl;have := dvd_pow_self 2 (show d≠0 by omega);omega
  have ord := unsigned_top_order qp q2 (od.of_dvd_nat dd) eq
  obtain ⟨oq,dv,ad⟩ := primitive_profile D dd hi qp q2 hit ord
  exact ⟨oq,hit,ord,dv,ad⟩

private theorem cap_of_no {n d : ℕ} {S : Finset ℕ} (D : Data n S) (dd : d∣padicValNat 2 n)
    (hi : 3<d) (no : ¬BillionPrimitive n S d) : ∀q∈topLayer d,q≤billionThreshold := by
  intro q qm
  obtain ⟨o,hit,ord,_⟩ := top_profile D dd hi qm
  by_contra! h
  exact no ⟨q,o,h,hit,ord⟩

theorem top_product_contradiction {n d t : ℕ} {S : Finset ℕ} (D : Data n S) (dd : d∣padicValNat 2 n)
    (pos : 0<d) (cap : d≤166666666) (budget : 30*t+3*(d/7+1)≤d)
    (low : ∀q∈topLayer d,q≤billionThreshold) (count : (topLayer d).card≤t) : False := by
  have res := D.residue
  have od : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have s := (seed_squarefree D).squarefree_of_dvd (binary_lift D dd)
  obtain ⟨card,small⟩ := support_size_below_billion D dd pos cap
  have lower := lower_layers_size card small
  have cover := shift_covered_by_lower (od.of_dvd_nat dd) s
  have top : (∏q∈topLayer d,q) ≤ 2^(30*t) := by
    calc (∏q∈topLayer d,q) ≤ ∏_q∈topLayer d,(2:ℕ)^30 := prod_le_prod' (fun q m => (low q m).trans (by decide))
         _ = (2:ℕ)^(30*(topLayer d).card) := by simp [pow_mul]
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ count)
  have h := cover.trans (Nat.mul_le_mul top lower)
  rw [←pow_add] at h
  have mono := Nat.pow_le_pow_right (by decide : 0<2) budget
  exact (Nat.not_succ_le_self _) (h.trans mono)

theorem billion_for_large_divisor {n d : ℕ} {S : Finset ℕ} (D : Data n S) (dd : d∣padicValNat 2 n)
    (hi : 100000≤d) : BillionPrimitive n S d := by
  by_cases cap : d≤166666666
  · by_contra no
    have low := cap_of_no D dd (by omega : 3<d) no
    let k (q : ℕ) := (q-1)/(6*d)
    have recover {q : ℕ} (m : q∈topLayer d) : q=6*d*k q+1 := by
      have h := Nat.div_mul_cancel (top_profile D dd (by omega) m).2.2.2.1
      rw [Nat.mul_comm] at h
      change 6*d*k q=q-1 at h
      have := (Nat.prime_of_mem_primeFactors (mem_filter.mp m).1).two_le
      omega
    have cnt : (topLayer d).card≤(Finset.range 1667).card := by
      apply card_le_card_of_injOn k
      · intro q qm
        apply mem_range.mpr
        by_contra! late
        have lb := Nat.mul_le_mul (show 600000≤6*d by omega) late
        have eq := recover qm
        have ub := low q qm
        change q≤1000000000 at ub
        omega
      · intro q qm r rm e
        exact (recover qm).trans ((congrArg (fun i => 6*d*i+1) e).trans (recover rm).symm)
    rw [card_range] at cnt
    exact top_product_contradiction D dd (by omega) cap (by omega) low cnt
  · have res := D.residue
    have od : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
    obtain ⟨q,qp,q2,hit,ord⟩ := EvenFiveOrders.binary_primitive od (seed_squarefree D) d dd
    obtain ⟨oq,dv,_⟩ := primitive_profile D dd (by omega) qp q2 hit ord
    have gt := qp.two_le
    have lower := Nat.le_of_dvd (by omega : 0<q-1) dv
    exact ⟨q,oq,by change 1000000000<q;omega,hit,ord⟩

end FiveNoFive
#print axioms FiveNoFive.top_product_contradiction
#print axioms FiveNoFive.billion_for_large_divisor
