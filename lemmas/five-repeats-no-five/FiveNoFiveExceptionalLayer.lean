import FiveNoFiveBillionFirst
import FiveExceptionalGrid
namespace FiveNoFive
open Finset

private theorem exceptional_divisors : ∀d∈(24484:ℕ).divisors, ¬d∣12242 →
    d=4 ∨ d=24484 := by
  intro d dm nd
  have dv : d∣4*6121 := Nat.dvd_of_mem_divisors dm
  have four (k : ℕ) (hk : k∣4) : k=1 ∨ k=2 ∨ k=4 :=
    (by decide : ∀v∈(4:ℕ).divisors, v=1 ∨ v=2 ∨ v=4) k (Nat.mem_divisors.mpr ⟨hk,by decide⟩)
  by_cases h : 6121∣d
  · obtain ⟨k,rfl⟩ := h
    have dk : k∣4 := (Nat.mul_dvd_mul_iff_left (by decide : 0<6121)).mp (by simpa only [Nat.mul_comm 4 6121] using dv)
    rcases four k dk with rfl|rfl|rfl
    · exact (nd (by decide)).elim
    · exact (nd (by decide)).elim
    · exact Or.inr rfl
  · have co := (Nat.Prime.coprime_iff_not_dvd (by norm_num1 : Nat.Prime 6121)).mpr h
    rcases four d (co.symm.dvd_of_dvd_mul_right dv) with rfl|rfl|rfl
    · exact (nd (by decide)).elim
    · exact (nd (by decide)).elim
    · exact Or.inl rfl

private theorem exceptional_index {q : ℕ} (gt : 2≤q) (pred : 24484∣q-1)
    (res : q%3≠2) (qp : q.Prime) : ∃k, q=73452*k+1 := by
  have high := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) pred
  have gt3 : 3<q := lt_of_lt_of_le (by decide : 3<24484) (high.trans (Nat.sub_le q 1))
  have n3 : ¬3∣q := fun h => gt3.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h)
  have one_of_res (v : ℕ) (h : v%3≠2) (nh : ¬3∣v) : v%3=1 := by omega
  have one := one_of_res q res n3
  have three_of_mod (v : ℕ) (h : v%3=1) : 3∣v-1 := by omega
  obtain ⟨k,ek⟩ := ((by decide +kernel : Nat.Coprime 3 24484).mul_dvd_of_dvd_of_dvd (three_of_mod q one) pred)
  change q-1=73452*k at ek
  exact ⟨k, (Nat.sub_add_cancel (le_trans (by decide) gt)).symm.trans (congrArg (·+1) ek)⟩

private theorem large_modulus_row {q u : ℕ} (gt : 1<q) (k : ℕ) (eq : q=73452*k+1)
    (cut : q≤1000000000) (rem : q∣u%q+1)
    (val : FermatIndexClosure.power 11 14 12242 q=u%q) : q=73453 := by
  have hi := Nat.le_of_dvd (Nat.succ_pos _) rem
  have lt := Nat.mod_lt u (by omega : 0<q)
  have key : FermatIndexClosure.power 11 14 12242 q=q-1 := val.trans (by omega)
  have row := FiveBillion.exceptionalChecked k (Nat.zero_le _) (by omega)
  simpa only [FiveBillion.exceptionalRow,←eq,key,bne_self_eq_false,Bool.or_false,
    beq_eq_false_iff_ne.mpr (show q≠1 by omega),Bool.false_or,beq_iff_eq] using row

theorem exceptional_layer_prime {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (oq : q∈ordinary n S) (cut : q≤billionThreshold)
    (base : q∣11^(12242:ℕ)+1) (full : q∣1+11^n.factorization 11) : q=61 ∨ q=73453 := by
  obtain ⟨qn,q2,ns⟩ := mem_filter.mp oq
  have qp := Nat.prime_of_mem_primeFactors qn
  let ord := orderOf (11:ZMod q)
  let _ : Fact q.Prime := ⟨qp⟩
  have cast := (ZMod.natCast_eq_zero_iff _ _).mpr base
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at cast
  have neg : (11:ZMod q)^12242 = -1 := eq_neg_of_add_eq_zero_left cast
  have per : ord∣24484 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 24484=12242*2 by decide,pow_mul,neg];norm_num
  have no : ¬ord∣12242 := by
    intro dv
    have yes := orderOf_dvd_iff_pow_eq_one.mp (show orderOf (11:ZMod q)∣12242 from dv)
    have nn : (1:ZMod q)=-1 := yes.symm.trans neg
    have zz : ((2:ℕ):ZMod q)=0 := by push_cast;linear_combination nn
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp zz))
  rcases exceptional_divisors ord (Nat.mem_divisors.mpr ⟨per,by decide⟩) no with small|regular
  · have four : orderOf (11:ZMod q)∣4 := by change ord∣4;rw [small]
    have pow4 := orderOf_dvd_iff_pow_eq_one.mp four
    have zd : ((14640:ℕ):ZMod q)=0 := by push_cast;linear_combination pow4
    have qb := (ZMod.natCast_eq_zero_iff _ _).mp zd
    exact eleven_small_candidates D big h13 qp q2 ((Nat.le_of_dvd (by decide : 0<14640) qb).trans (by decide)) full
  · have pred := MultiRepeat.pred_multiple qp (by decide : 0<24484) regular
    have gt := qp.two_le
    have res := D.simpleResidue q qn q2 (simple D qp q2 (Nat.dvd_of_mem_primeFactors qn) ns)
    obtain ⟨k,ek⟩ := exceptional_index gt pred res qp
    apply Or.inr
    apply large_modulus_row (u:=11^12242) qp.one_lt k ek cut
    · simpa only [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod] using base
    · exact FermatIndexClosure.power_eq (by decide : 12242<2^14)

end FiveNoFive
#print axioms FiveNoFive.exceptional_layer_prime
