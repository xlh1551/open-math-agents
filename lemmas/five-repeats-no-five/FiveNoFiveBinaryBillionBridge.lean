import FiveNoFiveBinaryAsymptotic
import FiveBinaryBillionCoverage
namespace FiveNoFive
open Finset FermatSquarefree

theorem billion_binary_of_rows {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (pp : p.Prime) (pa : p∣padicValNat 2 n) (high : 1777≤p) (rows : FiveBinaryBillionGrid.Bound p) :
    ∃q∈ordinary n S, billionThreshold<q ∧ q∣2^(padicValNat 2 n)+1 ∧ orderOf (2:ZMod q)=2*p := by
  obtain ⟨l,len,table⟩ := rows
  let B := block p
  have prof := prime_block_profile D pp pa (by omega : 3<p)
  have seedDv := (block_dvd pp.pos).trans (binary_lift D pa)
  have sq := (seed_squarefree D).squarefree_of_dvd seedDv
  by_contra! no
  have upper (q : ℕ) (m : q∈B.primeFactors) : q≤billionThreshold := by
    obtain ⟨o,v,r,_⟩ := prof q m
    by_contra! gt
    exact no q o gt v r
  have included : B.primeFactors ⊆ l.toFinset := by
    intro q qm
    obtain ⟨oq,_,_,dv,m8,m5,n4⟩ := prof q qm
    have sh := (Nat.dvd_of_mem_primeFactors qm).trans (block_dvd pp.pos)
    have gt := (Nat.prime_of_mem_primeFactors qm).two_le
    obtain ⟨k,ek⟩ := dv
    have eq : q=6*p*k+1 := by omega
    have first : 1≤k := by by_contra! h;rw [show k=0 by omega,mul_zero] at eq;omega
    have step : 0<6*p := by positivity
    have last : k<999999999/(6*p)+1 := by
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le step).mpr
      rw [Nat.mul_comm,←ek]
      have up := upper q qm
      change q≤1000000000 at up
      omega
    have slot := table k first last
    have ad : FiveBinaryBillionGrid.admissible q=true := by
      rcases m8 with a|a <;> simp [FiveBinaryBillionGrid.admissible,a,m5,n4]
    apply List.mem_toFinset.mpr
    apply List.contains_iff_mem.mp
    simpa only [FiveBinaryBillionGrid.row,←eq,ad,Nat.mod_eq_zero_of_dvd sh,
      bne_self_eq_false,Bool.not_true,Bool.false_or] using slot
  have cnt := (card_le_card included).trans (List.toFinset_card_le l)
  have cap : B≤billionThreshold^3 := by
    calc B = ∏q∈B.primeFactors,q := (Nat.prod_primeFactors_of_squarefree sq).symm
         _ ≤ ∏_q∈B.primeFactors,billionThreshold := Finset.prod_le_prod' (fun q m => upper q m)
         _ = billionThreshold^B.primeFactors.card := by simp
         _ ≤ billionThreshold^3 := Nat.pow_le_pow_right (by decide) (cnt.trans len)
  have form := prime_block_formula pp (by omega)
  change 3*B=2^p+1 at form
  have scale : 3*billionThreshold^3 < 2^100 := by decide +kernel
  have lb := Nat.pow_le_pow_right (by decide : 0<2) (show 100≤p by omega)
  have small := form ▸ Nat.mul_le_mul_left 3 cap
  omega

theorem billion_binary_index_from_coverage (checked : FiveBinaryBillionGrid.IndexRange 1777 71000)
    {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime) (pa : p∣padicValNat 2 n) (p7 : p≠7) :
    ∃q∈ordinary n S, billionThreshold<q ∧ q∣2^(padicValNat 2 n)+1 ∧ orderOf (2:ZMod q)=2*p := by
  by_cases hi : 71000≤p
  · exact billion_binary_of_large_index D pp pa hi
  have lower : 1777≤p := by
    by_contra! low
    rcases middle_prime_index D pp pa (by omega) with e|e <;> omega
  exact billion_binary_of_rows D pp pa lower (checked p lower (by omega) lower pp (index_one_mod_six D pp pa))

end FiveNoFive
#print axioms FiveNoFive.billion_binary_of_rows
#print axioms FiveNoFive.billion_binary_index_from_coverage
