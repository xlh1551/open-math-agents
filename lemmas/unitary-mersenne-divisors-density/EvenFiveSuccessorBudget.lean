import EvenFiveSecondGeneration
namespace EvenFiveSource
open OddFiveSeeds

private theorem weighted_count {t : ℕ} (ht : Odd t) (seeds : PrimitiveSeeds 2 t)
    (extra : ℕ → Prop) [DecidablePred extra]
    (twice : ∀ d, d∣t → extra d → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣2^t+1 ∧ q∣2^t+1 ∧
      orderOf (2:ZMod p)=2*d ∧ orderOf (2:ZMod q)=2*d) :
    t.divisors.card+(t.divisors.filter extra).card ≤ ((2^t+1).primeFactors.erase 2).card := by
  classical
  let S := (2^t+1).primeFactors.erase 2
  let g (p : ℕ) := orderOf (2:ZMod p)/2
  let fiber (d : ℕ) := S.filter (fun p => g p=d)
  have oddseed : ¬2∣2^t+1 := by
    have tn : t≠0 := by have := Nat.odd_iff.mp ht; omega
    have hd := dvd_pow_self 2 tn
    omega
  have in_fiber {p d : ℕ} (hp : p.Prime) (hs : p∣2^t+1) (o : orderOf (2:ZMod p)=2*d) :
      p∈fiber d := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨fun h => oddseed (h ▸ hs),Nat.mem_primeFactors.mpr ⟨hp,hs,Nat.succ_ne_zero _⟩⟩,?_⟩
    change orderOf (2:ZMod p)/2=d
    rw [o]; omega
  have cost (d : ℕ) (hd : d∈t.divisors) :
      1+(if extra d then 1 else 0)≤(fiber d).card := by
    have du := Nat.dvd_of_mem_divisors hd
    split_ifs with bonus
    · obtain ⟨p,q,hp,hq,ne,pseed,qseed,op,oq⟩ := twice d du bonus
      exact Finset.one_lt_card.mpr ⟨p,in_fiber hp pseed op,q,in_fiber hq qseed oq,ne⟩
    · obtain ⟨p,pp,_,pd,ord⟩ := seeds d du
      push_cast at ord
      exact Finset.card_pos.mpr ⟨p,in_fiber pp pd ord⟩
  calc t.divisors.card+(t.divisors.filter extra).card
         = ∑d∈t.divisors, (1+(if extra d then 1 else 0)) := by
           rw [Finset.sum_add_distrib]
           rw [Finset.card_filter]
           simp only [Finset.sum_const,smul_eq_mul,mul_one]
       _ ≤ ∑d∈t.divisors,(fiber d).card := Finset.sum_le_sum cost
       _ = (S.filter (fun p => g p∈t.divisors)).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
       _ ≤ S.card := Finset.card_le_card (Finset.filter_subset ..)

/-- Counting primes of the successor by their exact order gives a distinct
prime for every divisor of D=2^r−1, and an extra one for every prime divisor. -/
theorem successor_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime) :
    let d := 2^((padicValNat 2 n).factorization 2)-1
    d.divisors.card+d.primeFactors.card≤(2^d+1).primeFactors.card := by
  let r := (padicValNat 2 n).factorization 2
  let d := 2^r-1
  let F := 2^(2^r)+1
  have rp : r≠0 := by
    have b := (EvenFiveCompanion.prime_index_filter h hs four fp).1
    change ¬2∣r at b
    omega
  have pos := Nat.two_pow_pos r
  have odd : Odd d := Nat.odd_iff.mpr (by have := dvd_pow_self 2 rp; dsimp [d]; omega)
  have id : F+1=2*(2^d+1) := by
    dsimp [F,d]
    conv_lhs => lhs; lhs; rw [show 2^r=2^r-1+1 by omega,pow_succ]
    ring
  have dv : 2^d+1∣F+1 := id ▸ dvd_mul_left _ _
  have sq := (core_successor_squarefree h hs four fp).squarefree_of_dvd dv
  have cover := EvenFiveOrders.binary_primitive odd sq
  have count := weighted_count odd cover Nat.Prime (by
    intro l ld pp
    obtain ⟨p,q,hp,hq,ne,pd,qd,po,qo⟩ := two_per_prime h hs four fp pp ld
    have both := odd_divisor_seed (b:=2) odd ld
    exact ⟨p,q,hp,hq,ne,pd.trans both,qd.trans both,po,qo⟩)
  have same : d.divisors.filter Nat.Prime=d.primeFactors := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_divisors,Nat.mem_primeFactors]
    tauto
  rw [same] at count
  exact count.trans (Finset.card_le_card (Finset.erase_subset ..))

#print axioms successor_budget
end EvenFiveSource
