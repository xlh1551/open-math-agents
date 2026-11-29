import FiveNoFiveBillionExclusions
namespace FiveNoFive
open Finset

def billionThreshold := 1000000000

def orderTable (z j : ℕ) : Prop := ∃keep : List ℕ,
  FiveBillion.Good z (3*2^(j+1)) keep 0 ((billionThreshold-1)/(3*2^(j+1))+1) ∧
  ∀q∈keep, q∈gridExceptions

/-- Only a power of two in the order is assumed here. In particular the
conclusion applies to every odd prime of the lowest dyadic layer. -/
theorem billion_order_gap {n z j s q : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n)
    (table : orderTable z j) (jpos : 0<j) (lo : j+1≤s)
    (oq : q∈ordinary n S) (ord : orderOf (z:ZMod q)=2^s) : billionThreshold<q := by
  by_contra! cut
  obtain ⟨keep,rows,blocked⟩ := table
  obtain ⟨qn,q2,ns⟩ := mem_filter.mp oq
  have qp := Nat.prime_of_mem_primeFactors qn
  have gt := qp.two_le
  have div := MultiRepeat.pred_multiple qp (Nat.two_pow_pos s) ord
  have jl : 2^(j+1)∣q-1 := (pow_dvd_pow 2 lo).trans div
  have four : 4∣q-1 := (show 2^2∣2^(j+1) from pow_dvd_pow 2 (by omega)).trans jl
  have no3 : ¬3∣q := fun h => (show q≠3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h).symm
  have m3 := D.simpleResidue q qn q2 (simple D qp q2 (Nat.dvd_of_mem_primeFactors qn) ns)
  have three : 3∣q-1 := by omega
  obtain ⟨k,ek⟩ := ((by decide : Nat.Coprime 3 2).pow_right (j+1)).mul_dvd_of_dvd_of_dvd three jl
  have qeq : q=(3*2^(j+1))*k+1 := by omega
  have kbound : k<(billionThreshold-1)/(3*2^(j+1))+1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by positivity : 0<3*2^(j+1))).mpr
    rw [Nat.mul_comm,←ek]
    omega
  have short : s≤30 := by
    have lg := Nat.le_of_dvd (by omega : 0<q-1) div
    by_contra! late
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 30≤s by omega)
    change q≤1000000000 at cut
    omega
  have period : orderOf (z:ZMod q)∣2^30 := ord ▸ pow_dvd_pow 2 short
  have power := orderOf_dvd_iff_pow_eq_one.mp period
  have key := (ZMod.natCast_eq_natCast_iff' (z^(2^30)) 1 q).mp (by simpa only [Nat.cast_one,Nat.cast_pow] using power)
  rw [Nat.mod_eq_of_lt qp.one_lt] at key
  have row := rows k (Nat.zero_le _) kbound
  simp only [FiveBillion.row,←qeq,FiveBillion.squares_eq,key,beq_self_eq_true,Bool.not_true,Bool.false_or] at row
  exact forbidden_billion_exceptions D h13 (blocked q (List.contains_iff_mem.mp row)) oq

def aboveBillion (n : ℕ) (S : Finset ℕ) (z : ℕ) : Finset ℕ :=
  (large (ordinary n S) billionThreshold).filter (fun q => q∣1+z^n.factorization z)

theorem billion_repeated_root {n z j : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n)
    (zm : z∈S) (jpos : 0<j) (high : 2^j∣n.factorization z) (table : orderTable z j) :
    (aboveBillion n S z).Nonempty := by
  let e := n.factorization z
  let t := e.factorization 2
  let u := ordCompl[2] e
  have zp := ((D.repeated z).mp zm).1
  have zm' := mem_of_repeated D zm
  have ep : 0<e := zp.factorization_pos_of_dvd D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors zm')
  have jt : j≤t := (Nat.prime_two.pow_dvd_iff_le_factorization ep.ne').mp high
  have ou : Odd u := Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_ordCompl Nat.prime_two ep.ne' (even_iff_two_dvd.mp h))
  have zs : 4≤z := by rcases D.shape with h|h <;> rw [h] at zm <;> simp only [mem_insert,mem_singleton] at zm <;> omega
  obtain ⟨q,qp,q2,hit,ord,_⟩ := MultiRepeat.profile (b:=z) (s:=t) zs (by omega) ou (one_dvd u)
  have split : e=2^t*u := (Nat.ordProj_mul_ordCompl_eq_self e 2).symm
  have dv : q∣1+z^e := by simpa only [split,Nat.add_comm 1] using hit
  have qn := to_n qp q2 (dv.trans (shift D zm'))
  have ns := fun qs => repeated_misses_support D (Or.inl h13) zm qs dv
  have oq : q∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩,q2,ns⟩
  rw [mul_one] at ord
  exact ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨oq,billion_order_gap D h13 table jpos (by omega) oq ord⟩,dv⟩⟩

theorem count_billion_sources {n : ℕ} {S R : Finset ℕ} (D : Data n S) (sub : R⊆S)
    (roots : ∀z∈R,(aboveBillion n S z).Nonempty) : R.card≤(large (ordinary n S) billionThreshold).card := by
  have dis : Set.PairwiseDisjoint (↑R) (aboveBillion n S) := by
    intro z zm w wm ne
    apply disjoint_left.mpr
    intro q hq kq
    obtain ⟨lo,dv⟩ := mem_filter.mp hq
    obtain ⟨qn,q2,qs⟩ := mem_filter.mp (mem_filter.mp lo).1
    exact separated D (mem_of_repeated D (sub zm)) (mem_of_repeated D (sub wm)) ne
      (Nat.prime_of_mem_primeFactors qn) q2 qs dv (mem_filter.mp kq).2
  have out : R.biUnion (aboveBillion n S) ⊆ large (ordinary n S) billionThreshold := by
    intro q qm
    obtain ⟨z,_,hit⟩ := mem_biUnion.mp qm
    exact (mem_filter.mp hit).1
  have bound := card_le_card out
  rw [card_biUnion dis] at bound
  calc R.card = ∑_z∈R,1 := card_eq_sum_ones _
       _ ≤ _ := (sum_le_sum fun p pm => show 1≤(aboveBillion n S p).card from card_pos.mpr (roots p pm)).trans bound

end FiveNoFive
#print axioms FiveNoFive.billion_order_gap
#print axioms FiveNoFive.billion_repeated_root
#print axioms FiveNoFive.count_billion_sources
