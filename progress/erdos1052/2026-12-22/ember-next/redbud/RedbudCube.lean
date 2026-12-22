import RedbudThird

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ ξ η : ℤ} {f : ℕ → ℤ}

theorem redbud_cube (odd : Odd Q) (lp : 0<L) (np : 0<n)
    (units : ∀ p : ℕ, p.Prime → p∣Q → (¬(p:ℤ)∣P) ∧ (¬(p:ℤ)∣γ))
    (β : ℤ) (prior : ∀ i<n, (Q:ℤ)^(i+1)∣(L:ℤ)*P*ulmusCoeff α (β*Q) γ i) :
    Q^(n+1)∣L^3 := by
  have src : Q^(n+1)≠0 := pow_ne_zero _ odd.pos.ne'
  have dst : L^3≠0 := by positivity
  apply (Nat.factorization_le_iff_dvd src dst).mp
  intro p
  by_cases pp : p.Prime
  · by_cases hit : p∣Q^(n+1)
    · have pq := pp.dvd_of_dvd_pow hit
      obtain ⟨pn,pc⟩ := units p pp pq
      obtain ⟨b,high,x,nx,dv⟩ := redbud_third pp pq pn pc β np prior
      have x0 : x≠0 := fun eq => nx (eq.symm ▸ dvd_zero p)
      have two := pow_dvd_pow_of_dvd dv 3
      rw [←pow_mul,mul_pow,mul_comm b 3] at two
      have prod := (pow_dvd_pow Q high).trans two
      have step := (Nat.factorization_le_iff_dvd src (by positivity)).mpr prod p
      have miss : ¬p∣x^3 := fun h => nx (pp.dvd_of_dvd_pow h)
      rw [Nat.factorization_mul dst (by positivity),Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd miss,add_zero] at step
      exact step
    rw [Nat.factorization_eq_zero_of_not_dvd hit]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pp]
  exact Nat.zero_le _

theorem redbud_defect (odd : Odd Q) (big : 1<Q)
    (units : ∀ p : ℕ, p.Prime → p∣Q → (¬(p:ℤ)∣P) ∧ (¬(p:ℤ)∣γ))
    (β : ℤ) (lp : 0<l) (le : L=2^l-1) (base : Q∣L) (w : ℕ) :
    let b := ulmusCoeff α (β*Q) γ
    ∃ n : ℕ, 0<n ∧ n+2≤2*l ∧ Q^(n+1)∣L^3 ∧
      ¬(Q:ℤ)^(n+1)∣(L:ℤ)*(P*ulmusH Q (2^w) n b) := by
  intro b
  obtain ⟨p,pp,pq⟩ := Nat.exists_prime_and_dvd big.ne'
  obtain ⟨pn,pc⟩ := units p pp pq
  obtain ⟨n,np,hi,no,prior⟩ := nolana_first pp pq pn pc α β lp le base
  have gt := Nat.lt_two_pow_self (n:=l)
  refine ⟨n,np,hi,redbud_cube odd (by omega) np units β prior,?_⟩
  rw [←mul_assoc]
  exact fun dvd => no ((nolana_divides Q w n odd _ b prior).mp dvd)

#print axioms redbud_cube
#print axioms redbud_defect

end FiveSeedForest
