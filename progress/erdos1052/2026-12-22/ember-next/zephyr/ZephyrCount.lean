import ZephyrSift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zephyr_count {A B : Finset ℕ} (sub : A⊆range N) (divs : B⊆Icc 1 D)
    (valid : ∀b∈B,Squarefree b ∧ ZephyrValid g b.primeFactors)
    (safe : ∀x∈A, ∀p≤D, p.Prime → 4<p → g%p≠4 → ZephyrAvoids g (x+1) p) :
    let H := ∑b∈B,zephyrMass b
    (A.card:ℚ)*H^2 ≤ N*H+(D:ℚ)^4 := by
  have le : B.card≤D := (card_le_card divs).trans (by rw [Nat.card_Icc];omega)
  have maxB (b : ℕ) (hb : b∈B) : b≤D := (mem_Icc.mp (divs hb)).2
  apply zephyr_sift (F:=fun b x => zephyrForm b.primeFactors g (x+1)) sub le
  · intro x hx b hb
    refine zephyr_value (valid b hb).1 fun p hp => ?_
    obtain ⟨pp,big,ne⟩ := (valid b hb).2 p hp
    have pb := Nat.le_of_dvd (mem_Icc.mp (divs hb)).1 (Nat.dvd_of_mem_primeFactors hp)
    exact safe x hx p (pb.trans (maxB _ hb)) pp big ne
  intro b hb c hc
  exact zephyr_pair_bound (valid b hb).1 (valid c hc).1 (maxB b hb) (maxB c hc)
    (valid b hb).2 (valid c hc).2 N

theorem zephyr_bound {A B : Finset ℕ} (sub : A⊆range N) (divs : B⊆Icc 1 D)
    (valid : ∀b∈B,Squarefree b ∧ ZephyrValid g b.primeFactors)
    (safe : ∀x∈A, ∀p≤D, p.Prime → 4<p → g%p≠4 → ZephyrAvoids g (x+1) p)
    (one : 1∈B) (size : D^4≤N) :
    (A.card:ℚ)*(∑b∈B,zephyrMass b) ≤ 2*N := by
  let H := ∑b∈B,zephyrMass b
  have low : 1≤H := by
    have h := single_le_sum (s:=B) (f:=zephyrMass)
      (fun i _ => by unfold zephyrMass;positivity) one
    simpa [zephyrMass,H] using h
  have lim : (D:ℚ)^4≤N := by exact_mod_cast size
  have mul : (D:ℚ)^4≤N*H :=
    lim.trans ((le_mul_of_one_le_right (by positivity) low))
  have cap : (A.card:ℚ)*H^2≤N*H+(D:ℚ)^4 := zephyr_count sub divs valid safe
  change (A.card:ℚ)*H≤2*N
  apply le_of_mul_le_mul_right _ (show 0<H by linarith)
  rw [mul_assoc,←pow_two]
  exact cap.trans ((add_le_add le_rfl mul).trans_eq (by ring))

#print axioms zephyr_count
#print axioms zephyr_bound

end FiveSeedForest
