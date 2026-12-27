import AubrietaPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem aub_scale (m : T∈ascCandidates S p) (d : ℕ) (eq : d+charge T 2=p) :
    let M := aubOdd S T
    2*10^oddCost S T≤2^d ∧ 2^d<3*M ∧
    (2:ℚ)^d/(3*M)<arnRatio T ∧ arnRatio T≤(1+1/(2:ℚ)^31)*2^d/(3*M) := by
  intro M
  let j := charge T 2
  have pay : arnRatio T*(3*(M:ℚ))*2^j=(2:ℚ)^p+1 := ast_exact m (aub_split_pay m)
  obtain ⟨low,high⟩ := aub_power m
  have split : (2:ℕ)^d*2^j=2^p := by rw [←pow_add,eq]
  rw [←split] at low high
  have mp : 0<M := lt_of_lt_of_le (by positivity) (aub_range m).1
  have pos : (0:ℚ)<3*M := by positivity
  have lift : (2:ℚ)^d*2^j=2^p := by rw [←pow_add,eq]
  refine ⟨le_of_mul_le_mul_right low (by positivity),lt_of_mul_lt_mul_right high (by positivity),?_,?_⟩
  · apply (div_lt_iff₀ pos).mpr
    apply lt_of_mul_lt_mul_right _ (show (0:ℚ)≤2^j by positivity)
    rw [lift,pay]
    linarith
  apply (le_div_iff₀ pos).mpr
  apply le_of_mul_le_mul_right _ (show (0:ℚ)<2^j by positivity)
  rw [mul_assoc (1+1/(2:ℚ)^31),lift,pay]
  linarith [pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (ast_index m)]

def aubError (S D : Finset ℕ) (C b : ℕ) : ℚ :=
  2*((((astHeads D).card+(C-oddCost S D) : ℕ):ℚ)/(2^b+1)+1/(3*2^b))

def AubWindow (S D : Finset ℕ) (C M d b : ℕ) : Prop :=
  3*C+1≤d ∧ d≤7*C ∧ 2*10^C≤2^d ∧ 2^d<3*M ∧
  shiftProduct D∣2^(b*D.card)*(M*(∏ q∈D,q)) ∧
  (2:ℚ)^d/(3*M)<arnRatio D ∧
  arnRatio D*(1-aubError S D C b)≤(1+1/(2:ℚ)^31)*2^d/(3*M)

theorem aub_window (m : T∈ascCandidates S p) (big : 3≤b) (odd : Odd b) :
    AubWindow S (aubSmall T b) (oddCost S T) (aubOdd S T) (p-charge T 2) b := by
  obtain ⟨floor,ceil⟩ := aub_exponents m
  obtain ⟨lo,hi,lt,le⟩ := aub_scale m (p-charge T 2) (by omega)
  obtain ⟨left,right⟩ := aub_interval m big odd
  rw [←aub_exact m] at left right
  exact ⟨by omega,by omega,lo,hi,aub_capacity m b,lt.trans_le right,left.trans le⟩

#print axioms aub_scale
#print axioms aub_window

end FiveSeedForest
