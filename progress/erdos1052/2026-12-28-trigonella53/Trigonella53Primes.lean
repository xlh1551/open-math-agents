import Trigonella53Parity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

def tgnFixed : Finset ℕ := insert 2 (insert 3 (clvForced ∪ tlxU.toFinset))

theorem tgn_size : tgnFixed.card = 20 ∧ ∀ p ∈ clvForced, p < 2887 ∧ p ∉ trfBase := by
  decide +kernel

theorem tgn_fixed (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    tgnFixed ⊆ insert 2 (sourceForest n S 2) := by
  have three : 3 ∈ sourceForest n S 2 := by
    unfold sourceForest
    rw [canopy_seed]
    apply (arn_start D).base.inside 3 Nat.prime_three
    rw [arn_identity (arn_start D).odd]
    exact dvd_mul_right _ _
  have keys : tlxU.toFinset ⊆ lotChosen n S := by
    rcases ((trx_complete D large cost).2 at60).2.2 with same|extra
    · intro q qm
      rw [same]
      exact qm
    rw [extra]
    exact subset_insert _ _
  unfold tgnFixed
  refine insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem three)
    (union_subset ?_ ?_))
  · intro p pm
    by_contra miss
    obtain ⟨small, away⟩ := tgn_size.2 p pm
    obtain ⟨pf, _, out⟩ := mem_filter.mp (mem_of_mem_erase (clv_forced D large pm))
    have member : p ∈ kdnOutside n S false :=
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨pf, miss⟩, out⟩, by simp [clvDrop]⟩
    apply away
    rw [←(trf_complete D large cost at60).1]
    exact mem_filter.mpr ⟨member, small⟩
  intro p pm
  exact mem_insert_of_mem (mem_of_mem_erase (lot_inside n S (keys pm)))

/-- No residue restriction on r is needed for this smaller list. -/
theorem tgn_test : ∀ r ∈ tgnFixed, ∀ i ∈ List.range (r / 6 + 1), 13 ≤ 6*i+1 →
    6*i+1 ∣ r-1 → ¬r ∣ 2^(6*i+1)+1 := by
  decide +kernel

theorem tgn_absent {r t : ℕ} (pr : r.Prime) (big : 13 ≤ t) (res : t % 6 = 1)
    (small : 2*t < r) (ord : orderOf (-2 : ZMod r) = t) (hit : r ∣ 2^t+1) :
    r ∉ tgnFixed := by
  let : Fact r.Prime := ⟨pr⟩
  have nz : (-2 : ZMod r) ≠ 0 := by
    intro h
    have zero : ((2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination -h
    have := (ZMod.natCast_eq_zero_iff _ _).mp zero
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  have div : t ∣ r-1 := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  intro key
  have bound := tgn_test r key (t/6) (List.mem_range.mpr (by omega))
  rw [show 6*(t/6)+1 = t by omega] at bound
  exact bound big div hit

/-- The two different prime divisors at the descended index both
lie beyond the twenty fixed primes on the binary side. -/
theorem tgn_binary (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    22 ≤ (insert 2 (sourceForest n S 2)).card := by
  obtain ⟨t, Q, _, _, big, res, _, eq, _, _, _, _, factors,
    r, u, pr, rd, pu, ud, ne, _⟩ := arn_complete D large
  have step (p : ℕ) (pp : p.Prime) (dv : p ∣ Q) :
      p ∈ insert 2 (sourceForest n S 2) ∧ p ∉ tgnFixed := by
    obtain ⟨inside, ord, small⟩ := factors p pp dv
    have power : p ∣ 2^t+1 := by rw [eq]; exact dvd_mul_of_dvd_right dv _
    refine ⟨mem_insert_of_mem ?_, tgn_absent pp big res small ord power⟩
    unfold sourceForest
    rw [canopy_seed]
    exact inside
  obtain ⟨rm, ra⟩ := step r pr rd
  obtain ⟨um, ua⟩ := step u pu ud
  have away : r ∉ insert u tgnFixed := fun m => (mem_insert.mp m).elim ne ra
  have count := card_le_card (insert_subset rm (insert_subset um (tgn_fixed D large cost at60)))
  rw [card_insert_of_notMem away, card_insert_of_notMem ua, tgn_size.1] at count
  exact count

#print axioms tgn_size
#print axioms tgn_fixed
#print axioms tgn_test
#print axioms tgn_absent
#print axioms tgn_binary

end FiveSeedForest
