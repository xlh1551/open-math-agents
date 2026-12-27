import CalatheaRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n d t f a b F G k L : ℕ} {S T W V : Finset ℕ}

theorem clt_odd (D : Data n S) (paid : 0<oddCost S T) (cheap : oddCost S T<d) :
    1<aubOdd S T ∧ aubOdd S T≤79^d ∧ Odd (aubOdd S T) := by
  have ran : ∀ s∈S,11≤s ∧ s≤79 := by
    intro s sm
    rcases D.shape with h|h <;> rw [h] at sm <;>
      simp only [mem_insert,mem_singleton] at sm <;> omega
  have bounds : 11^oddCost S T≤aubOdd S T ∧ aubOdd S T≤79^oddCost S T := by
    unfold oddCost aubOdd
    rw [←prod_pow_eq_pow_sum,←prod_pow_eq_pow_sum]
    exact ⟨prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun s sm => Nat.pow_le_pow_left (ran s sm).1 _),
      prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun s sm => Nat.pow_le_pow_left (ran s sm).2 _)⟩
  refine ⟨(one_lt_pow₀ (by decide : 1<11) paid.ne').trans_le bounds.1,
    bounds.2.trans (Nat.pow_le_pow_right (by decide) cheap.le),?_⟩
  have none : ¬2∣aubOdd S T := by
    intro h
    obtain ⟨s,sm,sd⟩ := Nat.prime_two.prime.exists_mem_finset_dvd
      (show 2∣∏ u∈S,u^charge T u from h)
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ((D.repeated s).mp sm).1).mp
      (Nat.prime_two.dvd_of_dvd_pow sd)
    exact ((D.repeated s).mp sm).2.1 eq.symm
  exact Nat.odd_iff.mpr (by omega)

theorem clt_deficit (D : Data n S) (pos : 0<F) (clean : ∀ s∈insert 2 S,¬s∣F)
    (cap : F*shiftProduct (forest (ordinary n S) F)∣2*n)
    (hi : cltCut d≤a) (factor : L=1 ∨ L=11) (step : (2^a+1)*(L*F)=2^a*2^k+1)
    (paid : 0<oddCost S (forest (ordinary n S) F))
    (cheap : oddCost S (forest (ordinary n S) F)<d) :
    (cltB d:ℚ)*arnRatio (forest (ordinary n S) F)+1≤cltB d := by
  let Y := forest (ordinary n S) F
  let j := charge Y 2
  let M := aubOdd S Y
  have lp : 0<L := by omega
  have lo : Odd L := by rcases factor with rfl|rfl <;> decide
  have split : ascPay S Y=2^j*M :=
    prod_insert (show 2∉S from fun m => ((D.repeated 2).mp m).2.1 rfl)
  obtain ⟨big,le,odd⟩ := clt_odd D paid cheap
  change 1<M at big
  have mp : 0<M := by omega
  have lower : 1<L*M := big.trans_le (Nat.le_mul_of_pos_left _ lp)
  have small : L*M≤cltB d := Nat.mul_le_mul (show L≤11 by omega) le
  have ratio : arnRatio Y=((L*F:ℕ):ℚ)/((2^j*(L*M):ℕ):ℚ) := by
    have h : arnRatio Y=(F:ℚ)/(ascPay S Y:ℚ) := clt_price D pos clean cap
    rw [h,split]
    push_cast
    field_simp
  have nz : (0:ℚ)<((2^j*(L*M):ℕ):ℚ) := by positivity
  have top := arn_upper Y
  rw [ratio] at top
  have ceil : L*F≤2^j*(L*M) := by exact_mod_cast (div_le_one nz).mp top
  have gap := clt_round (clt_big hi) lower small (lo.mul odd) step ceil
  have cast : (cltB d:ℚ)*↑(L*F)+↑(2^j*(L*M):ℕ)≤(cltB d:ℚ)*↑(2^j*(L*M):ℕ) :=
    by exact_mod_cast gap
  change (cltB d:ℚ)*arnRatio Y+1≤cltB d
  rw [ratio,←mul_div_assoc,←le_sub_iff_add_le,div_le_iff₀ nz]
  linarith only [cast]

#print axioms clt_odd
#print axioms clt_deficit

end FiveSeedForest
