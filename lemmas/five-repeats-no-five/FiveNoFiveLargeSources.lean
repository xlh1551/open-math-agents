import FiveNoFiveWeightedIndexResults
namespace FiveNoFive
open Finset

private theorem grid41 : oddKeep.all (fun p => p%1024 != 1)=true := by decide +kernel
private theorem grid53 : broadKeep.all (fun p => p%1024 != 1)=true := by decide +kernel

theorem ordinary_order_gap {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (qm : q∈ordinary n S)
    (cong : 1024∣q-1) : 131071<q := by
  by_contra! small
  have qp := Nat.prime_of_mem_primeFactors (mem_filter.mp qm).1
  have gt := qp.two_le
  have res : q%1024=1 := by omega
  have mem : q∈FiveNoFive.small (ordinary n S) 131071 := mem_filter.mpr ⟨qm,small⟩
  rcases D.shape with shape|shape
  · have h := List.all_eq_true.mp grid41 q (List.mem_toFinset.mp (odd_cover D (shape.trans (by decide)) big h13 mem))
    simp [res] at h
  · have h := List.all_eq_true.mp grid53 q (List.mem_toFinset.mp (broad_cover D (shape.trans (by decide)) big h13 mem))
    simp [res] at h

theorem high_repeat_factor {n p q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pm : p∈S)
    (high : 512∣n.factorization p) (qp : q.Prime) (q2 : q≠2)
    (hit : q∣1+p^n.factorization p) : 131071<q := by
  have qn := to_n qp q2 (hit.trans (shift D (mem_of_repeated D pm)))
  have ns := fun qs => repeated_misses_support D (Or.inl h13) pm qs hit
  have ord : q∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩,q2,ns⟩
  exact ordinary_order_gap D big h13 ord (shift_order (j:=9) qp q2 high hit)

theorem repeat_multiple {n p : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n)
    (pm : p∈S) (mode : p≠11 ∨ 4∣n.factorization 11) : 512∣n.factorization p := by
  have cases : p=11 ∨ p=17 ∨ p=19 ∨ p=41 ∨ p=53 ∨ p=79 := by
    rcases D.shape with h|h <;> rw [h] at pm <;> simp only [mem_insert,mem_singleton] at pm <;> tauto
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact dvd_trans (by decide : 512∣2048) (high_eleven_of_four D (mode.resolve_left (fun h => h rfl)))
  · exact exp17_512 D h13 pm
  · exact dvd_trans (by decide : 512∣8192) (raisedExp19 D pm)
  · exact dvd_trans (by decide : 512∣8192) (raisedExp41 D pm)
  · exact dvd_trans (by decide : 512∣8192) (raisedExp53 D pm)
  · exact dvd_trans (by decide : 512∣4096) (raisedExp79 D pm)

theorem small_special_iff_binary {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (four : 4∣n.factorization 11)
    (qp : q.Prime) (q2 : q≠2) (small : q≤131071) :
    q∣specialProduct n S ↔ q∣2^(padicValNat 2 n)+1 := by
  constructor
  · intro hit
    obtain ⟨p,pm,dv⟩ := qp.prime.exists_mem_finset_dvd hit
    rcases mem_insert.mp pm with rfl|rp
    · simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using dv
    · exact (small.not_gt (high_repeat_factor D big h13 rp (repeat_multiple D h13 rp (Or.inr four)) qp q2 dv)).elim
  · intro hit
    have d : q∣1+2^n.factorization 2 := by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using hit
    exact d.trans (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) (mem_insert_self 2 S))

theorem exact_small_special_primes {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (four : 4∣n.factorization 11)
    (qp : q.Prime) (q2 : q≠2) (small : q≤100000) :
    q∣specialProduct n S ↔ q=3 ∨ (q=43 ∧ 7∣padicValNat 2 n) ∨
      (q=11923 ∧ 1987∣padicValNat 2 n) :=
  (small_special_iff_binary D big h13 four qp q2 (small.trans (by decide))).trans
    (exact_binary_primes D qp q2 small)

end FiveNoFive
#print axioms FiveNoFive.high_repeat_factor
#print axioms FiveNoFive.exact_small_special_primes
