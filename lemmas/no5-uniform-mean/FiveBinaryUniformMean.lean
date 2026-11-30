import FiveBinaryGroupedPayments
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000

theorem bounded_price_density (h B : ℕ) (bp : 0<B) :
    ∃C : ℕ,∀{n : ℕ} {S J : Finset ℕ},Data n S → (∀d∈J,d∣padicValNat 2 n) →
      (∀d∈J,1<d) → (∀d∈J,oddPrice S (blockForest n S d)≤B) →
      h*J.card≤(padicValNat 2 n).divisors.card+C := by
  classical
  let w:=h*labelBound B
  let N:=supportCut B w
  let K:=(64*B)*N
  let M:=supportPriceScale w B
  refine ⟨h*(5*M)+h*(5*B+2^K),?_⟩
  intro n S J D ids gt price
  let a:=padicValNat 2 n
  let P:=primeCut a N
  by_cases sparse : P.card≤w
  · have mp : 0<M:=by dsimp [M,supportPriceScale,centerHeight];positivity
    have count : J.card<5*M := by
      apply count_positive_premium D (Nat.mul_pos (by decide) mp) ids gt
      intro d dm
      have win:=few_local_price_premium D (ids d dm) (gt d dm) sparse (price d dm)
      have den : 2*((5*M:ℕ):ℚ)=10*(M:ℚ) := by push_cast;ring
      rw [den]
      exact win
    have small:=Nat.mul_le_mul_left h count.le
    omega
  · let L:=J.filter (fun d => scale d<64*B)
    let H:=J.filter (fun d => ¬scale d<64*B)
    let G:=L.filter (fun d => abundance (blockForest n S d)<1+(1/2:ℚ)^K/2)
    let E:=L.filter (fun d => ¬abundance (blockForest n S d)<1+(1/2:ℚ)^K/2)
    have split : L.card+H.card=J.card:=card_filter_add_card_filter_not _
    have split' : G.card+E.card=L.card:=card_filter_add_card_filter_not _
    have high : H.card<5*B := by
      apply capped_price_count (N:=64*B) D bp (fun d dm => ids d (mem_filter.mp dm).1)
        (fun d dm => gt d (mem_filter.mp dm).1) (Nat.lt_two_pow_self.le)
        (fun d dm => separated_of_scale (Nat.le_of_not_gt (mem_filter.mp dm).2)) (fun d dm => price d (mem_filter.mp dm).1)
    have expensive : E.card<2^K := by
      apply count_positive_premium D (by positivity)
        (fun d dm => ids d (mem_filter.mp (mem_filter.mp dm).1).1)
        (fun d dm => gt d (mem_filter.mp (mem_filter.mp dm).1).1)
      intro d dm
      have hi:=le_of_not_gt (mem_filter.mp dm).2
      have weight : 1/(2*((2^K:ℕ):ℚ))=(1/2:ℚ)^K/2 := by push_cast;rw [div_pow,one_pow];ring
      rw [weight]
      exact hi
    have enough : h*labelBound B≤2^P.card:= (show w≤P.card by omega).trans Nat.lt_two_pow_self.le
    have inside {d : ℕ} (dm : d∈G) : d∈J:=(mem_filter.mp (mem_filter.mp dm).1).1
    have good : h*G.card≤a.divisors.card := many_small_primes_count D
      (filter_subset _ _ : P⊆a.primeFactors) enough
      (fun p pm => Nat.mul_le_mul_left (64*B) (mem_filter.mp pm).2.le)
      (fun d dm => ids d (inside dm)) (fun d dm => gt d (inside dm))
      (fun d dm => (mem_filter.mp (mem_filter.mp dm).1).2)
      (fun d dm => price d (inside dm)) (fun d dm => (mem_filter.mp dm).2)
    change h*J.card≤a.divisors.card+_
    have rest : H.card+E.card≤5*B+2^K:=Nat.add_le_add high.le expensive.le
    calc h*J.card = h*G.card+h*(H.card+E.card) := by rw [←Nat.mul_add];congr 1;omega
         _ ≤ a.divisors.card+h*(5*B+2^K) := Nat.add_le_add good (Nat.mul_le_mul_left _ rest)
         _ ≤ _ := by omega

theorem bounded_cost_density (h e : ℕ) :
    ∃C : ℕ,∀{n : ℕ} {S : Finset ℕ},Data n S →
      h*(costLayer n S e).card≤(padicValNat 2 n).divisors.card+C := by
  obtain ⟨C,bound⟩:=bounded_price_density h (79^e) (by positivity)
  refine ⟨C,?_⟩
  intro n S D
  apply bound D (fun d m => (layer_spec m).1) (fun d m => (layer_spec m).2.1)
  intro d dm
  obtain ⟨ids,gt,cheap⟩:=layer_spec dm
  exact (price_facts D ids gt).2.1.trans (Nat.pow_le_pow_right (by decide) cheap)

theorem uniform_mean_cost (k : ℕ) :
    ∃C : ℕ,∀{n : ℕ} {S : Finset ℕ},Data n S →
      k*((padicValNat 2 n).divisors.card-1) ≤ (∑s∈S,n.factorization s)+C := by
  classical
  let B:=79^(2*k)
  obtain ⟨u,bound⟩:=bounded_price_density 2 B (by dsimp [B];positivity)
  refine ⟨k*(u+1),?_⟩
  intro n S D
  let a:=padicValNat 2 n
  let J:=properIndices a
  let L:=costLayer n S (2*k)
  let G:=J\L
  have sub : L⊆J:=filter_subset _ _
  have res:=D.residue
  have ap : 0<a:=by dsimp [a];omega
  have ac : 1≤a.divisors.card:=card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr ap.ne'⟩
  have count : J.card=a.divisors.card-1:=proper_card ap
  have near : 2*L.card≤a.divisors.card+u := by
    apply bound D (fun d m => (layer_spec m).1) (fun d m => (layer_spec m).2.1)
    intro d dm
    obtain ⟨ids,gt,cost⟩:=layer_spec dm
    exact (price_facts D ids gt).2.1.trans (Nat.pow_le_pow_right (by decide) cost)
  have size : G.card+L.card=J.card:=card_sdiff_add_card_eq_card sub
  have lower : 2*k*G.card≤∑d∈G,oddCost S (blockForest n S d) := by
    calc _ = ∑_d∈G,2*k := by simp [Nat.mul_comm]
         _ ≤ _ := by
           apply sum_le_sum
           intro d dm
           obtain ⟨dj,large⟩:=mem_sdiff.mp dm
           exact (Nat.lt_of_not_ge (fun h => large (mem_filter.mpr ⟨dj,h⟩))).le
  have budget:=total_odd_cost (J:=G) D (fun d m => (proper_spec (mem_sdiff.mp m).1).1)
  have p : J.card≤2*G.card+(u+1):=by omega
  change k*(a.divisors.card-1)≤_
  rw [←count]
  calc k*J.card ≤ k*(2*G.card+(u+1)) := Nat.mul_le_mul_left _ p
       _ = 2*k*G.card+k*(u+1) := by ring
       _ ≤ _ := Nat.add_le_add_right (lower.trans budget) _

theorem bounded_mean_divisors (k b : ℕ) :
    ∃N : ℕ,∀{n : ℕ} {S : Finset ℕ},Data n S →
      (∑s∈S,n.factorization s)≤ k*((padicValNat 2 n).divisors.card-1)+b →
      (padicValNat 2 n).divisors.card≤N := by
  obtain ⟨C,bound⟩:=uniform_mean_cost (k+1)
  refine ⟨C+b+1,?_⟩
  intro n S D cap
  have h:=bound D
  rw [Nat.add_mul,one_mul] at h
  omega
end FiveSeedForest
#print axioms FiveSeedForest.bounded_price_density
#print axioms FiveSeedForest.uniform_mean_cost
#print axioms FiveSeedForest.bounded_mean_divisors

#print axioms FiveSeedForest.bounded_cost_density
