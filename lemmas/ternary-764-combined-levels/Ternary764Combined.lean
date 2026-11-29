import Ternary764Excluded
import Ternary764FurtherExcluded
import Ternary764LastExcluded
namespace Ternary764
def priorLevels : List ℕ := [4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,23,25,26,27,29,30,32,36,38,39,42,52,55,58]
def verifiedLevels := priorLevels ++ extraLevels ++ furtherLevels ++ lastLevels

theorem coverage_count : verifiedLevels.Nodup ∧ verifiedLevels.length=118 := by decide +kernel

theorem coverage_interval : ∀ t < 17, 0<t → t+3∈verifiedLevels := by decide +kernel

theorem new_odd_multiples {t d k : ℕ} {S : Finset ℕ}
    (lev : t+3∈extraLevels++furtherLevels++lastLevels) (odd : Odd d)
    (pr : ∀ q∈S, q.Prime ∧ 3<q) :
    ¬ ((2^(8*2^t*d)+1)*(3^764+1)*∏q∈S,(q+1)) ∣ 2^k*3^764*∏q∈S,q := by
  simp only [List.mem_append] at lev
  rcases lev with (a|a)|a
  · exact excluded_odd_multiples a odd pr
  · exact further_odd_multiples a odd pr
  · exact last_odd_multiples a odd pr

/-- The first input is intellicoins1's merged checked_fermat_levels, written using list membership. -/
theorem interval_of_prior
    (prior : ∀ u ∈ priorLevels, ∀ S : Finset ℕ, (∀ q∈S,q.Prime ∧ 3<q) → ∀ k : ℕ,
      ¬ ((2^(2^u)+1)*(3^764+1)*∏q∈S,(q+1)) ∣ 2^k*3^764*∏q∈S,q)
    {t d k : ℕ} {S : Finset ℕ} (pos : 0<t) (lt : t<17) (odd : Odd d)
    (pr : ∀ q∈S,q.Prime ∧ 3<q) :
    ¬ ((2^(8*2^t*d)+1)*(3^764+1)*∏q∈S,(q+1)) ∣ 2^k*3^764*∏q∈S,q := by
  have lev := coverage_interval t lt pos
  simp only [verifiedLevels,List.mem_append] at lev
  rcases lev with ((p|p)|p)|p
  · intro contra
    have exp : 2^(t+3)=8*2^t := by rw [pow_add]; ring
    have div := odd.nat_add_dvd_pow_add_pow (2^(2^(t+3))) 1
    rw [one_pow,←pow_mul] at div
    rw [←exp] at contra
    exact prior (t+3) p S pr k ((Nat.mul_dvd_mul (Nat.mul_dvd_mul div (dvd_refl _)) (dvd_refl _)).trans contra)
  · exact excluded_odd_multiples p odd pr
  · exact further_odd_multiples p odd pr
  · exact last_odd_multiples p odd pr
end Ternary764
