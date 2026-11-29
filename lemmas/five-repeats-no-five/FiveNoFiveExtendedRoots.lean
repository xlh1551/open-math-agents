import FiveHighRootTables
namespace FiveNoFive
open Finset
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem no106963 {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : ¬106963∣n := by
  have irrelevant : (106963:ℕ)≠103 := by decide
  intro qn
  have qp : Nat.Prime 106963 := by norm_num1
  have pm := Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩
  have ep := simple D qp (by decide) qn (outside_actual D (by decide))
  have supplied : 13∣1+106963^n.factorization 106963 := by
    rw [ep,pow_one]
    decide
  exact irrelevant (unique_parent_of_13 D (ten_forced D big h13).2.2.2.2.2.2.1 pm supplied)

theorem extended_binary_primes {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (qp : q.Prime) (q2 : q≠2)
    (cut : q≤131071) (hit : q∣2^(padicValNat 2 n)+1) : q=3 ∨ q=43 ∨ q=11923 := by
  by_cases low : q≤100000
  · exact wide_binary_source D qp q2 low hit
  have qn := to_n qp q2 (hit.trans (seed D))
  have ns := fun qs => repeated_avoids_seed D qs hit
  have ordinaryQ : q∈small (ordinary n S) 131071 := mem_filter.mpr
    ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩,q2,ns⟩,cut⟩
  have pass : passesHigh q=true := by
    rcases D.shape with shape|shape
    · exact List.all_eq_true.mp table41 q (List.mem_toFinset.mp (odd_cover D (shape.trans (by decide)) big h13 ordinaryQ))
    · exact List.all_eq_true.mp table53 q (List.mem_toFinset.mp (broad_cover D (shape.trans (by decide)) big h13 ordinaryQ))
  have nq : q≠106963 := fun e => no106963 D big h13 (e ▸ qn)
  simp only [passesHigh,decide_eq_false low,beq_eq_false_iff_ne.mpr nq,Bool.false_or] at pass
  obtain ⟨p,t,pp,pa,large,tp,eq,dv⟩ := wide_order_witness D qp q2 (by omega) (by omega) (by omega) hit
  have lower := Nat.mul_le_mul_left (6*t) large
  have upper : t≤14 := by omega
  have i : t-1∈List.range 14 := List.mem_range.mpr (by omega)
  have check := List.all_eq_true.mp pass (t-1) i
  have tpos : 0<6*t := by omega
  have ex : q-1=6*t*p := by omega
  have div : (q-1)/(6*t)=p := by rw [ex,Nat.mul_div_cancel_left _ tpos]
  have r := index_one_mod_six D pp pa
  have no : FermatIndexClosure.power 2 18 (7*p) q ≠ q-1 := by
    simpa [show t-1+1=t by omega,div,←eq,r] using check
  have lb := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 6 tp)
  simp only [Nat.mul_one] at lb
  have bd : 7*p < 2^18 := by omega
  rw [FermatIndexClosure.power_eq bd] at no
  have rem : q∣2^(7*p)%q+1 := by simpa only [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod] using dv
  have gt := Nat.le_of_dvd (Nat.succ_pos _) rem
  have lt := Nat.mod_lt (2^(7*p)) qp.pos
  exact (no (by omega)).elim

theorem extended_root_filter {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    (2^(padicValNat 2 n)+1).primeFactors.filter (·≤131071) =
    (2^(padicValNat 2 n)+1).primeFactors.filter (·≤100000) := by
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨pm,cut⟩
    refine ⟨pm,?_⟩
    by_contra! gt
    have p2 : p≠2 := by omega
    rcases extended_binary_primes D big h13 (Nat.prime_of_mem_primeFactors pm) p2 cut
      (Nat.dvd_of_mem_primeFactors pm) with rfl|rfl|rfl <;> omega
  · rintro ⟨pm,cut⟩
    exact ⟨pm,cut.trans (by decide)⟩

theorem extended_special_roots {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (four : 4∣n.factorization 11)
    (qp : q.Prime) (q2 : q≠2) (small : q≤131071) :
    q∣specialProduct n S ↔ q=3 ∨ (q=43 ∧ 7∣padicValNat 2 n) ∨
      (q=11923 ∧ 1987∣padicValNat 2 n) := by
  rw [small_special_iff_binary D big h13 four qp q2 small]
  by_cases lo : q≤100000
  · exact exact_binary_primes D qp q2 lo
  · constructor
    · intro dv
      rcases extended_binary_primes D big h13 qp q2 small dv with rfl|rfl|rfl <;> omega
    · rintro (rfl|⟨rfl,_⟩|⟨rfl,_⟩) <;> omega

end FiveNoFive
#print axioms FiveNoFive.extended_binary_primes
