import FiveBinaryBoundedSupport
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxHeartbeats 2500000

theorem bounded_support_budget {n e w : ℕ} {S J : Finset ℕ} (D : Data n S)
    (ids : ∀d∈J,d∣padicValNat 2 n) (gt : ∀d∈J,1<d) (support : ∀d∈J,d.primeFactors.card≤w) :
    (e+1)*J.card≤(e+1)*(5*supportPriceScale w (79^e)) + ∑s∈S,n.factorization s := by
  classical
  let cost (d : ℕ):=oddCost S (blockForest n S d)
  let L:=J.filter (fun d => cost d≤e)
  have inc : L⊆J := filter_subset _ _
  have few:=capped_bounded_support D (fun d (m : d∈L) => ids d (inc m))
    (fun d m => gt d (inc m)) (fun d m => support d (inc m)) (fun _ m => (mem_filter.mp m).2)
  have cap:=Nat.mul_le_mul_left (e+1) few.le
  have hlo : (J\L).card*(e+1)≤∑d∈J\L,cost d := by
    rw [←sum_const_nat (s:=J\L) (f:=fun _ : ℕ => e+1) (m:=e+1) (fun _ _ => rfl)]
    apply sum_le_sum
    intro d m
    obtain ⟨jm,abs⟩:=mem_sdiff.mp m
    exact Nat.lt_of_not_ge (fun low => abs (mem_filter.mpr ⟨jm,low⟩))
  have costSum : (∑d∈J\L,cost d)≤∑s∈S,n.factorization s := total_odd_cost D (fun d m => ids d (mem_sdiff.mp m).1)
  have count:=card_sdiff_add_card_eq_card inc
  rw [←count,Nat.mul_add,Nat.mul_comm (e+1) (J\L).card]
  omega

/-- With a fixed bound on the number of distinct prime factors of the binary
exponent, its divisor count admits an arbitrarily large linear penalty. -/
theorem bounded_distinct_divisor_growth {n e w : ℕ} {S : Finset ℕ} (D : Data n S)
    (support : (padicValNat 2 n).primeFactors.card≤w) :
    (e+1)*((padicValNat 2 n).divisors.card-1)≤
      (e+1)*(5*supportPriceScale w (79^e)) + ∑s∈S,n.factorization s := by
  let a:=padicValNat 2 n
  let J:=a.divisors.erase 1
  have res:=D.residue
  have ap : 0<a := by dsimp [a];omega
  have ids (d : ℕ) (m : d∈J) := Nat.dvd_of_mem_divisors (mem_of_mem_erase m)
  have gt (d : ℕ) (m : d∈J) : 1<d := by
    obtain ⟨ne,mem⟩:=mem_erase.mp m
    have pos:=Nat.pos_of_mem_divisors mem
    omega
  have few (d : ℕ) (m : d∈J) : d.primeFactors.card≤w :=
    (card_le_card (Nat.primeFactors_mono (ids d m) ap.ne')).trans support
  have done:=bounded_support_budget (e:=e) D ids gt few
  have count:=card_erase_add_one (Nat.one_mem_divisors.mpr ap.ne')
  change J.card+1=a.divisors.card at count
  change (e+1)*(a.divisors.card-1) ≤ _
  simpa only [←count,Nat.add_sub_cancel] using done
end FiveSeedForest
#print axioms FiveSeedForest.bounded_support_budget
#print axioms FiveSeedForest.bounded_distinct_divisor_growth
