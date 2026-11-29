import FiveNoFiveElevenSmall
namespace FiveNoFive
open Finset
set_option maxHeartbeats 1500000

theorem exact_eleven_small {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (qp : q.Prime) (q2 : q≠2) (cut : q≤131071) :
    q∣1+11^n.factorization 11 ↔
      n.factorization 11%4=2 ∧ (q=61 ∨ (q=73453 ∧ 6121∣n.factorization 11/2)) := by
  have wm : 11∈S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have ev := all_repeated_even D wm
  let u := n.factorization 11/2
  have eq : n.factorization 11=2*u := by dsimp[u];omega
  constructor
  · intro dv
    have nf : ¬4∣n.factorization 11 := fun h => cut.not_gt (high_repeat_factor D big h13 wm
      (repeat_multiple D h13 wm (Or.inr h)) qp q2 dv)
    have od : Odd u := Nat.odd_iff.mpr (by omega)
    refine ⟨by omega,?_⟩
    rcases eleven_small_candidates D big h13 qp q2 cut dv with eq'|rfl
    · exact Or.inl eq'
    · exact Or.inr ⟨rfl,(eleven_73453_period od eq).mp dv⟩
  · rintro ⟨m,h⟩
    have od : Odd u := Nat.odd_iff.mpr (by omega)
    rcases h with rfl|⟨rfl,dv⟩
    · have hit := (by decide : 61∣11^2+1).trans
        (by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow (11^2) 1)
      simpa only [eq,pow_mul,Nat.add_comm 1] using hit
    · exact (eleven_73453_period od eq).mpr dv

theorem all_small_special_primes {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (qp : q.Prime) (q2 : q≠2) (cut : q≤131071) :
    q∣specialProduct n S ↔ q=3 ∨ (q=43 ∧ 7∣padicValNat 2 n) ∨ (q=11923 ∧ 1987∣padicValNat 2 n) ∨
      (n.factorization 11%4=2 ∧ (q=61 ∨ (q=73453 ∧ 6121∣n.factorization 11/2))) := by
  have binary : q∣2^(padicValNat 2 n)+1 ↔ q=3 ∨ (q=43 ∧ 7∣padicValNat 2 n) ∨ (q=11923 ∧ 1987∣padicValNat 2 n) := by
    by_cases small : q≤100000
    · exact exact_binary_primes D qp q2 small
    · constructor
      · intro h
        rcases extended_binary_primes D big h13 qp q2 cut h with rfl|rfl|rfl <;> omega
      · rintro (rfl|⟨rfl,_⟩|⟨rfl,_⟩) <;> omega
  have eleven := exact_eleven_small D big h13 qp q2 cut
  suffices q∣specialProduct n S ↔ q∣2^(padicValNat 2 n)+1 ∨ q∣1+11^n.factorization 11 by
    simp only [this,binary,eleven,or_assoc]
  constructor
  · intro hit
    obtain ⟨p,pm,dv⟩ := qp.prime.exists_mem_finset_dvd hit
    rcases mem_insert.mp pm with rfl|sm
    · exact Or.inl (by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using dv)
    · by_cases eq : p=11
      · exact Or.inr (eq ▸ dv)
      · exact (cut.not_gt (high_repeat_factor D big h13 sm (repeat_multiple D h13 sm (Or.inl eq)) qp q2 dv)).elim
  · rintro (bin|el)
    · have dv : q∣1+2^n.factorization 2 := by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using bin
      exact dv.trans (dvd_prod_of_mem (fun p => 1+p^n.factorization p) (mem_insert_self 2 S))
    · have wm : 11∈S := by rcases D.shape with h|h <;> rw [h] <;> decide
      exact el.trans (dvd_prod_of_mem (fun p => 1+p^n.factorization p) (mem_insert_of_mem wm))

theorem exceptional_73453_chain {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 73453∣n) :
    1933∣n ∧ 967∣n := by
  have b := ordinary_successor D (by norm_num1 : Nat.Prime 73453) (by decide) (outside_actual D (by decide)) hit
    (by norm_num1 : Nat.Prime 1933) (by decide) (by decide)
  exact ⟨b,ordinary_successor D (by norm_num1 : Nat.Prime 1933) (by decide) (outside_actual D (by decide)) b
    (by norm_num1 : Nat.Prime 967) (by decide) (by decide)⟩

end FiveNoFive
#print axioms FiveNoFive.exact_eleven_small
#print axioms FiveNoFive.all_small_special_primes
#print axioms FiveNoFive.exceptional_73453_chain
