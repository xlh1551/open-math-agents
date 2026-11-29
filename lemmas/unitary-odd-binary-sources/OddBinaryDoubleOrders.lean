import OddBinaryBlockResidues
namespace OddBinarySources
open FermatSquarefree FourEightSupplier EvenFiveSource

def doubleIndex (d : ℕ) : Prop := 1<d ∧ Squarefree d ∧
  (d.primeFactors.card≠2 ∨ ∃ p∈d.primeFactors, p%4=1)

theorem double_block {n D d : ℕ} (C : Core n D) (dd : d∣D) (two : doubleIndex d) :
    ∃ q r : ℕ, q∈simple n ∧ r∈simple n ∧ q≠r ∧ q.Prime ∧ r.Prime ∧
      q∣block d ∧ r∣block d ∧ q%120=19 ∧ Odd ((q+1).factorization 5) ∧
      orderOf (2:ZMod q)=2*d ∧ orderOf (2:ZMod r)=2*d := by
  obtain ⟨hi,sf,extra⟩ := two
  obtain ⟨q,qm,qp,qb,qr,odd,ord⟩ := squarefree_five_source C dd hi sf
  have comp : ¬(block d).Prime := by
    intro pr
    have one := necessary_singleton_shape C dd hi sf pr
    rcases extra with ne|⟨p,pm,pe⟩
    · exact ne one.1
    · have := one.2 p pm;omega
  have square := C.square.squarefree_of_dvd ((block_dvd (by omega : 0<d)).trans
    (OddFiveSeeds.odd_divisor_seed (b:=2) C.odd dd))
  obtain ⟨a,eq⟩ := qb
  have ab : 1<a := by
    by_contra! bad
    rcases (show a=0 ∨ a=1 by omega) with z|z
    · rw [z,mul_zero] at eq;exact square.ne_zero eq
    · rw [z,mul_one] at eq;exact comp (eq ▸ qp)
  obtain ⟨r,rp,ra⟩ := Nat.exists_prime_and_dvd ab.ne'
  have rb := ra.trans (eq ▸ dvd_mul_left a q : a∣block d)
  have ne : q≠r := by
    rintro rfl
    exact (Nat.squarefree_iff_prime_squarefree.mp square q qp) (eq ▸ Nat.mul_dvd_mul_left q ra)
  exact ⟨q,r,qm,(C.classes hi dd rp rb).1,ne,qp,rp,⟨a,eq⟩,rb,qr,odd,ord,block_order rp rb dd C.odd C.square⟩

noncomputable def binaryDoubleCount (m : ℕ) : ℕ := by
  classical
  exact (m.divisors.filter doubleIndex).card

theorem binary_double_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n)) :
    (padicValNat 2 n).divisors.card+binaryDoubleCount (padicValNat 2 n)≤(binaryRoots n).card := by
  classical
  let m := padicValNat 2 n
  let B := binaryRoots n
  let f (p : ℕ) := orderOf (2:ZMod p)/2
  let fiber (d : ℕ) := B.filter (fun p => f p=d)
  have C := odd_core h hs mo
  have member {d p : ℕ} (pp : p.Prime) (seed : p∣2^m+1) (ord : orderOf (2:ZMod p)=2*d) :
      p∈fiber d := by
    have ne : p≠5 := fun eq => five_absent mo (eq ▸ seed)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pp,seed,by positivity⟩⟩,by dsimp [f];rw [ord];omega⟩
  have cost (d : ℕ) (mem : d∈m.divisors) : 1+(if doubleIndex d then 1 else 0)≤(fiber d).card := by
    have dd := Nat.dvd_of_mem_divisors mem
    split_ifs with extra
    · obtain ⟨q,r,_,_,ne,qp,rp,qb,rb,_,_,qo,ro⟩ := double_block C dd extra
      have sd := (block_dvd (show 0<d by have := extra.1;omega)).trans (OddFiveSeeds.odd_divisor_seed (b:=2) mo dd)
      exact Finset.one_lt_card.mpr ⟨q,member qp (qb.trans sd) qo,r,member rp (rb.trans sd) ro,ne⟩
    · obtain ⟨q,qp,_,seed,ord⟩ := EvenFiveOrders.binary_primitive mo C.square d dd
      exact Finset.card_pos.mpr ⟨q,member qp seed ord⟩
  calc
    _ = ∑d∈m.divisors,(1+(if doubleIndex d then 1 else 0)) := by
      change m.divisors.card+(m.divisors.filter doubleIndex).card=_
      rw [Finset.sum_add_distrib,Finset.card_filter]
      simp only [Finset.sum_const,smul_eq_mul,mul_one]
    _ ≤ ∑d∈m.divisors,(fiber d).card := Finset.sum_le_sum cost
    _ = (B.filter (fun p => f p∈m.divisors)).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ _ := Finset.card_le_card (Finset.filter_subset ..)

theorem joint_double_exponents {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (four : n.factorization 5%8=4) :
    recurringCount n + (padicValNat 2 n).divisors.card + binaryDoubleCount (padicValNat 2 n) +
      2^(padicValNat 2 n).primeFactors.card + 5 ≤ padicValNat 2 n := by
  have a := full_count h hs four
  have b := binary_double_count h hs mo
  have c := squarefree_binary_count h hs mo
  have cap := weighted_joint_support h hs four
  omega
end OddBinarySources
