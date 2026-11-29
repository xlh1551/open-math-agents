import OrdinaryBlockMembership
namespace OrdinaryDyadicSupport
open Finset
open OrdinaryDyadicReference.Fixed257CanonicalFibre (descendants)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def keyOf (S : Finset ℕ) := ∑p∈S,p
def core3967 := insert 3967 core607

abbrev WindowTable := List (ℕ × List (ℕ × ℕ))

/-- Each row stores the last exponent below the lower endpoint and the last
one at or below the upper endpoint, truncated at 888. -/
def certified (C : Finset ℕ) (data : WindowTable) (allowed : Finset (ℕ×ℕ)) : Prop :=
  ∀S∈blockOptions C,∀j∈range 5,
    let bounds := ((data.lookup (keyOf S)).getD [])[j]?.getD (0,0)
    let a := bounds.1
    let b := bounds.2
    (a=0 ∨ (257/256:ℚ)^a≤eulerMass S*2^j) ∧
    (888≤b ∨ ((1+1/65536:ℚ)*2/eulerMass (C \ S))*2^j < (257/256:ℚ)^(b+1)) ∧
    (a=b ∨ (b=a+1 ∧ (a,keyOf S)∈allowed))

instance (C : Finset ℕ) (data : WindowTable) (allowed : Finset (ℕ×ℕ)) :
    Decidable (certified C data allowed) := by unfold certified;infer_instance

theorem read_windows {C S : Finset ℕ} {data : WindowTable} {allowed : Finset (ℕ×ℕ)}
    (audit : certified C data allowed) (sm : S∈blockOptions C) {j v : ℕ} (small : v<888)
    (lo : eulerMass S*(2:ℚ)^j < (257/256:ℚ)^(v+1))
    (hi : (257/256:ℚ)^(v+1) ≤ ((1+1/65536)*2/eulerMass (C \ S))*(2:ℚ)^j) :
    (v,keyOf S)∈allowed := by
  have unit : (1:ℚ)≤257/256 := by norm_num
  have endp : (257/256:ℚ)^888 < 2^5 := by decide +kernel
  have early := (pow_le_pow_right₀ unit (by omega : v+1≤888)).trans_lt endp
  have ml : 1≤eulerMass S := one_le_prod (fun p pm => le_add_of_nonneg_right (by positivity))
  have lim : (2:ℚ)^j < 2^5 := lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) ml) (lo.trans early)
  have jj : j<5 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp lim
  obtain ⟨lower,upper,span⟩ := audit S sm j (mem_range.mpr jj)
  let entry := ((data.lookup (keyOf S)).getD [])[j]?.getD (0,0)
  change entry.1=0 ∨ _^entry.1≤_ at lower
  change 888≤entry.2 ∨ _<_^(entry.2+1) at upper
  change entry.1=entry.2 ∨ entry.2=entry.1+1 ∧ (entry.1,keyOf S)∈allowed at span
  have L : entry.1<v+1 := by
    rcases lower with z|z
    · omega
    · by_contra! no
      exact (not_lt_of_ge (pow_le_pow_right₀ unit no)) (z.trans_lt lo)
  have R : v+1≤entry.2 := by
    rcases upper with z|z
    · omega
    · by_contra! no
      exact (not_lt_of_ge (pow_le_pow_right₀ unit (show entry.2+1≤v+1 by omega))) (hi.trans_lt z)
  rcases span with none|⟨one,valid⟩
  · omega
  · rwa [show v=entry.1 by omega]

def table607 : WindowTable := [
  (0,[(0,0),(177,177),(355,355),(533,533),(711,711)]),
  (634,[(134,134),(311,312),(489,489),(667,667),(845,845)]),
  (230,[(35,35),(213,213),(390,391),(568,568),(746,746)]),
  (864,[(169,169),(347,347),(525,525),(702,703),(880,880)]),
  (31,[(8,8),(185,186),(363,363),(541,541),(719,719)]),
  (665,[(142,142),(320,320),(497,497),(675,675),(853,853)]),
  (261,[(43,43),(221,221),(399,399),(576,577),(754,754)]),
  (895,[(177,177),(355,355),(533,533),(711,711),(888,888)])]

def allowed607 : Finset (ℕ×ℕ) := {(185,31),(311,634),(390,230),(576,261),(702,864)}

theorem checked607 : certified core607 table607 allowed607 := by decide +kernel

def table1783 : WindowTable := [
  (0,[(0,0),(177,177),(355,355),(533,533),(711,711)]),
  (27,[(133,133),(311,311),(489,489),(667,667),(844,845)]),
  (2013,[(35,35),(213,213),(391,391),(568,569),(746,746)]),
  (2040,[(169,169),(347,347),(524,524),(702,702),(880,880)]),
  (1022,[(8,8),(186,186),(363,364),(541,541),(719,719)]),
  (1049,[(142,142),(319,320),(497,497),(675,675),(853,853)]),
  (3035,[(43,44),(221,221),(399,399),(577,577),(755,755)]),
  (3062,[(177,177),(355,355),(533,533),(711,711),(888,888)])]

def allowed1783 : Finset (ℕ×ℕ) := {(43,3035),(319,1049),(363,1022),(568,2013),(844,27)}

theorem checked1783 : certified core1783 table1783 allowed1783 := by decide +kernel

def table3967 : WindowTable := [
  (0,[(0,0),(177,177),(355,355),(533,533),(711,711)]),
  (634,[(134,134),(311,311),(489,489),(667,667),(845,845)]),
  (230,[(35,35),(213,213),(390,391),(568,568),(746,746)]),
  (864,[(169,169),(347,347),(525,525),(702,702),(880,880)]),
  (3998,[(8,8),(186,186),(363,363),(541,541),(719,719)]),
  (4632,[(142,142),(320,320),(497,497),(675,675),(853,853)]),
  (4228,[(43,43),(221,221),(399,399),(576,577),(754,754)]),
  (4862,[(177,177),(355,355),(533,533),(711,711),(888,888)])]

def allowed3967 : Finset (ℕ×ℕ) := {(390,230),(576,4228)}

theorem checked3967 : certified core3967 table3967 allowed3967 := by decide +kernel

theorem actual_charge_table {n l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (pr : l.Prime) (dl : l∣padicValNat 2 n/8) (away : l≠257) {C : Finset ℕ} (cs : C⊆ordinary n 257)
    {data : WindowTable} {allowed : Finset (ℕ×ℕ)} (audit : certified C data allowed) :
    let T := descendants (ordinary n 257) (primeFactor l)
    888≤localCharge T ∨ (localCharge T,keyOf (C∩T))∈allowed := by
  let T := descendants (ordinary n 257) (primeFactor l)
  by_cases big : 888≤localCharge T
  · exact Or.inl big
  obtain ⟨j,lo,hi⟩ := actual_block_window hn sole ha pr dl away cs
  exact Or.inr (read_windows audit (actual_block_option hn sole ha pr dl away cs) (by omega : localCharge T<888) lo hi)

#print axioms checked607
#print axioms checked1783
#print axioms checked3967
#print axioms actual_charge_table
end OrdinaryDyadicSupport
