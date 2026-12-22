import AsterPair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aster_count {A B : Finset ℕ} (sub : A⊆range N) (divs : B⊆Icc 1 D)
    (valid : ∀b∈B,Squarefree b ∧ ZephyrValid g b.primeFactors)
    (safe : ∀x∈A, ∀p≤D, p.Prime → 4<p → g%p≠4 → ZephyrAvoids g ((x+1)*12+u) p) :
    let H := ∑b∈B,zephyrMass b
    (A.card:ℚ)*H^2 ≤ N*H+(D:ℚ)^4 := by
  have le : B.card≤D := (card_le_card divs).trans (by rw [Nat.card_Icc];omega)
  have maxB (b : ℕ) (hb : b∈B) : b≤D := (mem_Icc.mp (divs hb)).2
  apply zephyr_sift (F:=fun b x => zephyrForm b.primeFactors g ((x+1)*12+u)) sub le
  · intro x hx b hb
    refine zephyr_value (valid b hb).1 fun p hp => ?_
    obtain ⟨pp,big,ne⟩ := (valid b hb).2 p hp
    have pb := Nat.le_of_dvd (mem_Icc.mp (divs hb)).1 (Nat.dvd_of_mem_primeFactors hp)
    exact safe x hx p (pb.trans (maxB _ hb)) pp big ne
  intro b hb c hc
  exact aster_pair_bound (valid b hb).1 (valid c hc).1 (maxB b hb) (maxB c hc)
    (valid b hb).2 (valid c hc).2 u N

theorem aster_bound {A B : Finset ℕ} (sub : A⊆range N) (divs : B⊆Icc 1 D)
    (valid : ∀b∈B,Squarefree b ∧ ZephyrValid g b.primeFactors)
    (safe : ∀x∈A, ∀p≤D, p.Prime → 4<p → g%p≠4 → ZephyrAvoids g ((x+1)*12+u) p)
    (one : 1∈B) :
    (A.card:ℚ)*(∑b∈B,zephyrMass b) ≤ N+(D:ℚ)^4 := by
  let H := ∑b∈B,zephyrMass b
  have low : 1≤H := by
    have h := single_le_sum (s:=B) (f:=zephyrMass)
      (fun i _ => by unfold zephyrMass;positivity) one
    simpa [zephyrMass,H] using h
  have mul : (D:ℚ)^4≤(D:ℚ)^4*H := le_mul_of_one_le_right (by positivity) low
  have cap : (A.card:ℚ)*H^2≤N*H+(D:ℚ)^4 := aster_count sub divs valid safe
  change (A.card:ℚ)*H≤N+(D:ℚ)^4
  apply le_of_mul_le_mul_right _ (show 0<H by linarith)
  rw [mul_assoc,←pow_two]
  exact cap.trans ((add_le_add le_rfl mul).trans_eq (by ring))

noncomputable def asterSurvivors (N D g u : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun x => ∀p≤D,Nat.Prime p → 4<p → g%p≠4 → ZephyrAvoids g ((x+1)*12+u) p

theorem aster_sieve (pos : 0<D) (g u N : ℕ) :
    ((asterSurvivors N D g u).card:ℚ)*(∑ b∈zephyrDivisors D g,zephyrMass b) ≤ N+(D:ℚ)^4 := by
  refine aster_bound (g:=g) (u:=u) (A:=asterSurvivors N D g u) (B:=zephyrDivisors D g)
    (filter_subset _ _) (filter_subset _ _) ?_ ?_ (zephyr_one pos g)
  · intro b hb
    obtain ⟨_,square,co⟩ := mem_filter.mp hb
    exact ⟨square,zephyr_valid co⟩
  intro x hx
  exact (mem_filter.mp hx).2

#print axioms aster_count
#print axioms aster_bound
#print axioms aster_sieve

end FiveSeedForest
