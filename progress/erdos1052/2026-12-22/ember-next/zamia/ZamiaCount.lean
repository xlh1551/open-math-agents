import ZamiaPair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zamia_value (hb : Squarefree b) (ok : ∀p∈b.primeFactors, ¬p∣E+D*x) :
    zamiaForm b.primeFactors D E x = zamiaMass b := by
  unfold zamiaForm zamiaMass
  calc
    _ = ∏p∈b.primeFactors, (1:ℚ)/p := by
      refine prod_congr rfl fun p hp => ?_
      have ne : (x*D+E)%p≠0 := by
        rw [mul_comm,add_comm]
        exact fun h => ok p hp (Nat.dvd_of_mod_eq_zero h)
      simp [zamiaWeight,zamiaMark,zephyrDelta,ne]
    _ = _ := by
      rw [prod_div_distrib,prod_const,one_pow,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hb]

theorem zamia_count {A B : Finset ℕ} (sub : A⊆range N) (divs : B⊆Icc 1 X)
    (valid : ∀b∈B,Squarefree b ∧ ZamiaValid D b.primeFactors)
    (safe : ∀x∈A, ∀p≤X, p.Prime → ¬p∣E+D*(x+1)) :
    let H := ∑b∈B,zamiaMass b
    (A.card:ℚ)*H^2 ≤ N*H+(X:ℚ)^4 := by
  have le : B.card≤X := (card_le_card divs).trans (by rw [Nat.card_Icc];omega)
  have maxB (b : ℕ) (hb : b∈B) : b≤X := (mem_Icc.mp (divs hb)).2
  apply zephyr_sift (F:=fun b x => zamiaForm b.primeFactors D E (x+1)) sub le
  · intro x hx b hb
    refine zamia_value (valid b hb).1 fun p hp => ?_
    obtain ⟨pp,_⟩ := (valid b hb).2 p hp
    have pb := Nat.le_of_dvd (mem_Icc.mp (divs hb)).1 (Nat.dvd_of_mem_primeFactors hp)
    exact safe x hx p (pb.trans (maxB _ hb)) pp
  intro b hb c hc
  exact zamia_pair_bound (valid b hb).1 (valid c hc).1 (maxB b hb) (maxB c hc)
    (valid b hb).2 (valid c hc).2 N

theorem zamia_bound {A B : Finset ℕ} (sub : A⊆range N) (divs : B⊆Icc 1 X)
    (valid : ∀b∈B,Squarefree b ∧ ZamiaValid D b.primeFactors)
    (safe : ∀x∈A, ∀p≤X, p.Prime → ¬p∣E+D*(x+1))
    (one : 1∈B) (size : 64*X^4≤N) :
    (A.card:ℚ)*(∑b∈B,zamiaMass b) ≤ (65/64)*N := by
  let H := ∑b∈B,zamiaMass b
  have low : 1≤H := by
    have h := single_le_sum (s:=B) (f:=zamiaMass)
      (fun i _ => by unfold zamiaMass;positivity) one
    simpa [zamiaMass,H] using h
  have lim : 64*(X:ℚ)^4≤N := by exact_mod_cast size
  have mul : 64*(X:ℚ)^4≤N*H :=
    lim.trans ((le_mul_of_one_le_right (by positivity) low))
  have cap : (A.card:ℚ)*H^2≤N*H+(X:ℚ)^4 := zamia_count sub divs valid safe
  change (A.card:ℚ)*H≤(65/64)*N
  apply le_of_mul_le_mul_right _ (show 0<H by linarith)
  rw [mul_assoc,←pow_two]
  linarith

#print axioms zamia_value
#print axioms zamia_count
#print axioms zamia_bound

end FiveSeedForest
