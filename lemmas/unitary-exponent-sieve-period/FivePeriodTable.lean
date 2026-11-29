import FiveSupplierConsequences
import FivePeriodData

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)
private theorem three_not_binary {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) : ¬3∣padicValNat 2 n := by
  intro dm
  have re := binary_residue_unconditional h hs res big large
  have eq : padicValNat 2 n=6*(2*(padicValNat 2 n/12)+1) := by omega
  have seed : 13∣2^(padicValNat 2 n)+1 := by
    rw [eq,pow_mul]
    exact (by decide : 13∣2^6+1).trans (by simpa only [one_pow] using
      (show Odd (2*(padicValNat 2 n/12)+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (2^6) 1)
  obtain ⟨hP,_,E⟩ := setup h hs
  have sq := S_sq hP (hK5 _) E (by decide : Nat.Prime 13) (by decide) (by decide)
  apply sq
  exact (Nat.mul_dvd_mul seed (seed_thirteen res)).trans (dvd_mul_right _ _)

theorem forbidden_primes_coprime {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) :
    ∀ p∈forbiddenOddPrimes, p.Prime ∧ p≠2 ∧ ¬p∣padicValNat 2 n := by
  intro p mem
  simp only [forbiddenOddPrimes,List.mem_cons,List.mem_map] at mem
  rcases mem with rfl|⟨⟨d,q⟩,sm,rfl⟩
  · exact ⟨Nat.prime_three,by decide,three_not_binary h hs res big large⟩
  · obtain ⟨dp,dr,qp,ql,qr,div⟩ := periodValid_sound (List.all_eq_true.mp periodRows_correct (d,q) sm)
    change Nat.Prime d at dp
    change d%2=1 at dr
    change 5<q at ql
    exact ⟨dp,by omega,binary_divisor_obstruction h hs res big large (Nat.odd_iff.mpr dr) qp (by omega) (by omega) qr div⟩
end FiveLeafProduct
