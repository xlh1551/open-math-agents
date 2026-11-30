import FiveBinaryForestDensity
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxHeartbeats 2000000

private theorem gap_contradiction {A K F : ℚ} (largeA : 8≤A) (largeK : 8≤K)
    (identity : (A+1)*F=A*K+1) (dens : 21*A*(1-F/K)≤16) : False := by
  have kpos : 0<K := by linarith
  have mult:=mul_le_mul_of_nonneg_right dens kpos.le
  have clean : 21*A*(K-F)≤16*K := by
    calc _ = (21*A*(1-F/K))*K := by field_simp [kpos.ne']
         _ ≤ _ := mult
  have outer:=mul_le_mul_of_nonneg_right clean (show 0≤A+1 by linarith)
  have eq:=congrArg (fun x : ℚ => 21*A*x) identity
  have ak:=mul_le_mul_of_nonneg_left largeK (show 0≤A by linarith)
  have ka:=mul_le_mul_of_nonneg_right largeA kpos.le
  nlinarith only [outer,eq,ak,ka,largeA]

/-- Every nontrivial quotient of two nested odd binary indices above 1 consumes
one of the repeated odd primes somewhere among its descendants. -/
theorem every_quotient_paid {n b c : ℕ} {S : Finset ℕ} (D : Data n S)
    (base : 3≤b) (bc : b<c) (multiple : b∣c) (ca : c∣padicValNat 2 n) :
    ∃s∈S,0<charge (forest (ordinary n S) ((2^c+1)/(2^b+1))) s := by
  classical
  let F:=(2^c+1)/(2^b+1)
  let k:=c-b
  have res:=D.residue
  have co:=(Nat.odd_iff.mpr (by omega : padicValNat 2 n%2=1)).of_dvd_nat ca
  have bo:=co.of_dvd_nat multiple
  have divc:=OddFiveSeeds.odd_divisor_seed (b:=2) co multiple
  have eq : (2^b+1)*F=2^c+1 := Nat.mul_div_cancel' divc
  have seed : F∣2^(padicValNat 2 n)+1 := (show F∣2^c+1 from eq ▸ dvd_mul_left _ _).trans (binary_lift D ca)
  have sk : 3≤k := by
    obtain ⟨t,ht⟩:=multiple
    have ht2 : 2≤t := by by_contra! small;interval_cases t <;> simp_all
    have lower:=Nat.mul_le_mul_left b ht2
    dsimp [k];omega
  have src : (2^b+1)*F=2^b*2^k+1 := by rw [←pow_add,Nat.add_sub_of_le bc.le,eq]
  by_contra! no
  have dens:=unpaid_density D seed src base bo (by omega) (fun s m => Nat.eq_zero_of_le_zero (no s m))
  have largeA : (8:ℚ)≤2^b := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) base
  have largeK : (8:ℚ)≤2^k := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) sk
  exact gap_contradiction largeA largeK (by exact_mod_cast src) dens
end FiveSeedForest
#print axioms FiveSeedForest.every_quotient_paid
