import FiveBinaryEveryQuotient
import FiveBinaryForestPartition
namespace FiveSeedForest
open FiveNoFive Finset FermatSquarefree
set_option maxHeartbeats 2000000

theorem prime_power_ratio {p j : ℕ} (hp : p.Prime) (odd : Odd p) :
    (2^(p^j)+1)*block (p^(j+1))=2^(p^(j+1))+1 := by
  have steps:=block_product (a:=p^j) odd.pow
  have next:=block_product (a:=p^(j+1)) odd.pow
  rw [Nat.prod_divisors_prime_pow hp] at steps next
  rw [prod_range_succ,steps] at next
  exact next

theorem prime_power_paid {n p j : ℕ} {S : Finset ℕ} (D : Data n S) (hp : p.Prime)
    (jpos : 0<j) (divides : p^(j+1)∣padicValNat 2 n) :
    ∃s∈S,0<charge (blockForest n S (p^(j+1))) s := by
  have pd:= (dvd_pow_self p (by omega : j+1≠0)).trans divides
  have modp:=index_one_mod_six D hp pd
  have m:=hp.two_le
  have odd : Odd p:=Nat.odd_iff.mpr (by omega)
  have lower : 3≤p^j := by
    have pw:=Nat.pow_le_pow_right hp.pos (show 1≤j by omega)
    rw [pow_one] at pw
    omega
  have inc:=Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self j)
  have pp : p^j∣p^(j+1) := pow_dvd_pow _ (Nat.le_succ _)
  obtain ⟨s,sm,ds⟩:=every_quotient_paid D lower inc pp divides
  have eq:=prime_power_ratio (j:=j) hp odd
  have div : (2^(p^(j+1))+1)/(2^(p^j)+1)=block (p^(j+1)) := by
    rw [←eq,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  exact ⟨s,sm,by simpa only [div,blockForest] using ds⟩

/-- Disjoint prime-power indices each force an actual repeated odd prime occurrence. -/
theorem paid_indices_budget {n : ℕ} {S J : Finset ℕ} (D : Data n S)
    (divides : ∀d∈J,d∣padicValNat 2 n)
    (paid : ∀d∈J,∃s∈S,0<charge (blockForest n S d) s) :
    J.card≤∑s∈S,n.factorization s := by
  calc J.card = ∑d∈J,1 := card_eq_sum_ones J
       _ ≤ ∑d∈J,∑s∈S,charge (blockForest n S d) s := by
         apply sum_le_sum
         intro d dm
         obtain ⟨s,sm,h⟩:=paid d dm
         exact (show 1≤charge (blockForest n S d) s by omega).trans (single_le_sum (fun _ _ => Nat.zero_le _) sm)
       _ = ∑s∈S,∑d∈J,charge (blockForest n S d) s := sum_comm
       _ ≤ _ := by
         apply sum_le_sum
         intro s sm
         have val:=total_block_charge (s:=s) D divides
         obtain ⟨sp,s2,_⟩:=(D.repeated s).mp sm
         have no : ¬s∣2 := fun h => s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp h)
         simpa only [Nat.factorization_mul (by decide : 2≠0) D.perfect.2.ne',Finsupp.add_apply,
           Nat.factorization_eq_zero_of_not_dvd no,zero_add] using val
end FiveSeedForest
#print axioms FiveSeedForest.prime_power_ratio
#print axioms FiveSeedForest.prime_power_paid
#print axioms FiveSeedForest.paid_indices_budget
