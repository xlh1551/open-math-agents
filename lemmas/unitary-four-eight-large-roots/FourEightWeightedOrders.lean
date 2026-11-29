import FourEightDoubleOrders
import FourEightBonusTable
namespace FourEightSupplier
open EvenFiveSource

def indices (n : ℕ) := (n.factorization 5/4).divisors.erase 1
def bonusIndex (r : ℕ) : Bool := decide (r=55511 ∨ r.Prime ∧ (r%39=10 ∨ hitsBonus r=true))
def weight (n : ℕ) := (indices n).card+((indices n).filter fun r => bonusIndex r=true).card

theorem weighted_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (C : Closed (simple n)) : weight n ≤ (largeSeeds n).card := by
  classical
  let f (p : ℕ) := orderOf (5:ZMod p)/8
  let fiber (d : ℕ) := (largeSeeds n).filter (fun p => f p=d)
  have inFiber {d p : ℕ} (w : largeWitness n d p) : p∈fiber d := by
    apply Finset.mem_filter.mpr
    exact ⟨w.1,by dsimp [f];rw [w.2];omega⟩
  have cost (d : ℕ) (hd : d∈indices n) :
      1+(if bonusIndex d=true then 1 else 0)≤(fiber d).card := by
    obtain ⟨ne,dm⟩ := Finset.mem_erase.mp hd
    have dv := Nat.dvd_of_mem_divisors dm
    split_ifs with hit
    · have two : ∃ p q : ℕ, p≠q ∧ largeWitness n d p ∧ largeWitness n d q := by
        rcases of_decide_eq_true hit with spec|⟨rp,rr|row⟩
        · subst d;exact two_for_55511 h hs four C dv
        · exact two_for_progression h hs four C rp dv rr
        · by_cases eq : d=55511
          · subst d;exact two_for_55511 h hs four C dv
          · exact pair_of_table h hs four C rp dv eq row
      obtain ⟨p,q,no,a,b⟩ := two
      exact Finset.one_lt_card.mpr ⟨p,inFiber a,q,inFiber b,no⟩
    · have ns : d≠55511 := fun eq => hit (eq ▸ (by decide : bonusIndex 55511=true))
      obtain ⟨p,_,large,mem,pd,ord⟩ := primitive_above_four_million h hs four (all_segments C) dv ne ns
      exact Finset.card_pos.mpr ⟨p,inFiber ⟨Finset.mem_filter.mpr ⟨mem,large,pd⟩,ord⟩⟩
  calc
    weight n = ∑d∈indices n,(1+(if bonusIndex d=true then 1 else 0)) := by
      rw [weight,Finset.sum_add_distrib,Finset.card_filter]
      simp only [Finset.sum_const,smul_eq_mul,mul_one]
    _ ≤ ∑d∈indices n,(fiber d).card := Finset.sum_le_sum cost
    _ = ((largeSeeds n).filter (fun p => f p∈indices n)).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ (largeSeeds n).card := Finset.card_le_card (Finset.filter_subset ..)

theorem always_above_four_million {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (source : ∀ p∈simple n, 3∣p+1 → 5000≤p) (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) :
    ∃ q : ℕ, q.Prime ∧ 4000000<q ∧ q∣n ∧ q∣1+5^n.factorization 5 := by
  have pos : 0<(indices n).card := Finset.card_pos.mpr ⟨n.factorization 5/4,
    Finset.mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩⟩⟩
  have hc := weighted_count h hs four (closed_simple h hs source big large four)
  unfold weight at hc
  obtain ⟨q,mem⟩ := Finset.card_pos.mp (show 0<(largeSeeds n).card by omega)
  obtain ⟨orig,sz,div⟩ := Finset.mem_filter.mp mem
  exact ⟨q,(Nat.mem_primeFactors.mp orig).1,sz,(Nat.mem_primeFactors.mp orig).2.1,div⟩

theorem weighted_size {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (source : ∀ p∈simple n, 3∣p+1 → 5000≤p) (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) :
    4000001^(weight n)≤n := by
  have subset : largeSeeds n ⊆ n.primeFactors := Finset.filter_subset _ _
  have prodDvd := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) subset).trans (Nat.prod_primeFactors_dvd n)
  calc
    4000001^(weight n) ≤ 4000001^(largeSeeds n).card :=
      Nat.pow_le_pow_right (by decide) (weighted_count h hs four (closed_simple h hs source big large four))
    _ = ∏ _q ∈ largeSeeds n, 4000001 := by simp
    _ ≤ ∏ q ∈ largeSeeds n, q := Finset.prod_le_prod' fun q hq => (Finset.mem_filter.mp hq).2.1
    _ ≤ n := Nat.le_of_dvd h.2 prodDvd
end FourEightSupplier
