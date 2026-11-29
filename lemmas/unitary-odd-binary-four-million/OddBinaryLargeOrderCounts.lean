import OddBinaryExceptionalPair
import FourEightWeightedOrders
namespace OddBinaryIndices
open OddBinarySources EvenFiveSource FermatSquarefree

def largeBinary (n : ℕ) := n.primeFactors.filter (fun p => 4000000<p ∧ p∣2^(padicValNat 2 n)+1)
def binaryIndices (n : ℕ) := (padicValNat 2 n).divisors.erase 1
noncomputable def binaryWeight (n : ℕ) := (binaryIndices n).card + binaryDoubleCount (padicValNat 2 n)
def Shortlist (n : ℕ) := ∀ q : ℕ, q.Prime → q∣2^(padicValNat 2 n)+1 → q≤4000000 → q=3 ∨ q=1942153

private theorem small_order {d q : ℕ} (large : 1<d) (ord : orderOf (2:ZMod q)=2*d) :
    (q=3 ∨ q=1942153) → d=80923 ∧ q=1942153 := by
  rintro (rfl|rfl)
  · have div : orderOf (2:ZMod 3)∣2 := orderOf_dvd_of_pow_eq_one (by decide)
    rw [ord] at div
    have := Nat.le_of_dvd (by decide : 0<2) div
    omega
  · have kill : (2:ZMod 1942153)^(2*80923)=1 := by
      have hold : 1942153∣2^80923+1 := by decide +kernel
      have cc := (ZMod.natCast_eq_zero_iff _ _).mpr hold
      push_cast at cc
      have eq : (2:ZMod 1942153)^80923 = -1 := by linear_combination cc
      rw [Nat.mul_comm,pow_mul,eq]
      norm_num
    have div := orderOf_dvd_of_pow_eq_one kill
    rw [ord] at div
    obtain v|v := (Nat.dvd_prime (by norm_num : Nat.Prime 80923)).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) div)
    · omega
    · exact ⟨v,rfl⟩

section
variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (short : Shortlist n)
include h hs mo short

private theorem member_large {q d : ℕ} (big : 1<d) (qp : q.Prime) (seed : q∣2^(padicValNat 2 n)+1)
    (ord : orderOf (2:ZMod q)=2*d) (other : d≠80923 ∨ q≠1942153) : q∈largeBinary n := by
  have hi : 4000000<q := by
    by_contra! low
    obtain ⟨idx,exc⟩ := small_order big ord (short q qp seed low)
    exact other.elim (fun ne => ne idx) (fun ne => ne exc)
  have G := graph h hs mo (dvd_refl _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp
    (G.root _ qp (by omega) (by omega) seed)).1,hi,seed⟩

theorem two_large_of_double {d : ℕ} (dd : d∣padicValNat 2 n) (two : doubleIndex d) :
    ∃ p q : ℕ, p≠q ∧ p∈largeBinary n ∧ q∈largeBinary n ∧
    orderOf (2:ZMod p)=2*d ∧ orderOf (2:ZMod q)=2*d := by
  by_cases eq : d=80923
  · subst d
    obtain ⟨p,q,ne,pp,qp,pn,qn,pd,qd,po,qo⟩ := exceptional_pair h hs mo dd
    exact ⟨p,q,ne,member_large h hs mo short two.1 pp pd po (Or.inr pn),
      member_large h hs mo short two.1 qp qd qo (Or.inr qn),po,qo⟩
  · obtain ⟨p,q,_,_,ne,pp,qp,pb,qb,_,_,po,qo⟩ := double_block (odd_core h hs mo) dd two
    have sd := (block_dvd (show 0<d by have := two.1;omega)).trans (OddFiveSeeds.odd_divisor_seed (b:=2) mo dd)
    exact ⟨p,q,ne,member_large h hs mo short two.1 pp (pb.trans sd) po (Or.inl eq),
      member_large h hs mo short two.1 qp (qb.trans sd) qo (Or.inl eq),po,qo⟩

theorem one_large_each {d : ℕ} (dd : d∣padicValNat 2 n) (big : 1<d) :
    ∃ q∈largeBinary n, orderOf (2:ZMod q)=2*d := by
  by_cases eq : d=80923
  · subst d
    obtain ⟨p,_,_,pp,_,pn,_,pd,_,po,_⟩ := exceptional_pair h hs mo dd
    exact ⟨p,member_large h hs mo short big pp pd po (Or.inr pn),po⟩
  · obtain ⟨q,qp,_,seed,ord⟩ := EvenFiveOrders.binary_primitive mo (odd_core h hs mo).square d dd
    exact ⟨q,member_large h hs mo short big qp seed ord (Or.inl eq),ord⟩

theorem weight_of_shortlist : binaryWeight n ≤ (largeBinary n).card := by
  classical
  let m := padicValNat 2 n
  let f (p : ℕ) := orderOf (2:ZMod p)/2
  let fiber (d : ℕ) := (largeBinary n).filter (fun p => f p=d)
  have member {p d : ℕ} (mem : p∈largeBinary n) (ord : orderOf (2:ZMod p)=2*d) : p∈fiber d :=
    Finset.mem_filter.mpr ⟨mem,by dsimp [f];rw [ord];omega⟩
  have cost (d : ℕ) (dm : d∈binaryIndices n) :
      1+(if doubleIndex d then 1 else 0)≤(fiber d).card := by
    obtain ⟨ne,md⟩ := Finset.mem_erase.mp dm
    have dd := Nat.dvd_of_mem_divisors md
    have pos := Nat.pos_of_dvd_of_pos dd (show 0<padicValNat 2 n by have := Nat.odd_iff.mp mo;omega)
    split_ifs with hit
    · obtain ⟨p,q,ne,pm,qm,po,qo⟩ := two_large_of_double h hs mo short dd hit
      exact Finset.one_lt_card.mpr ⟨p,member pm po,q,member qm qo,ne⟩
    · obtain ⟨q,qm,qo⟩ := one_large_each h hs mo short dd (by omega)
      exact Finset.card_pos.mpr ⟨q,member qm qo⟩
  have eq : (m.divisors.filter doubleIndex)=(binaryIndices n).filter doubleIndex := by
    ext d
    simp only [binaryIndices,Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun ⟨mem,hi⟩ => ⟨⟨(ne_of_gt hi.1),mem⟩,hi⟩,fun ⟨⟨_,mem⟩,hi⟩ => ⟨mem,hi⟩⟩
  calc
    binaryWeight n = ∑ d ∈ binaryIndices n,(1+(if doubleIndex d then 1 else 0)) := by
      change (binaryIndices n).card+(m.divisors.filter doubleIndex).card=_
      rw [eq,Finset.sum_add_distrib,Finset.card_filter]
      simp
    _ ≤ ∑d∈binaryIndices n,(fiber d).card := Finset.sum_le_sum cost
    _ = ((largeBinary n).filter (fun p => f p∈binaryIndices n)).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ _ := Finset.card_le_card (Finset.filter_subset ..)
end
end OddBinaryIndices
