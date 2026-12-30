import Amaryllis53Reach

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {q a d f : ℕ}

/-- A binary modular power certificate avoids expanding a large
ordinary power in a kernel decision. -/
theorem aml_power (room : 512*d < 2^f)
    (check : FermatIndexClosure.power 17 f (512*d) q = 1%q) :
    17^(512*d) ≡ 1 [MOD q] := by
  rw [FermatIndexClosure.power_eq room] at check
  exact check

/-- If an odd power of 17^512 is one modulo q, no multiple of the
required exponent level can give minus one modulo q. -/
theorem aml_odd (big : 2 < q) (level : 512 ∣ a) (odd : Odd d)
    (one : 17^(512*d) ≡ 1 [MOD q]) : ¬q ∣ 17^a+1 := by
  obtain ⟨k,rfl⟩ := level
  intro hit
  have lift := odd.nat_add_dvd_pow_add_pow (17^(512*k)) 1
  rw [←pow_mul, one_pow, show 512*k*d = 512*d*k by ring] at lift
  have hd := hit.trans lift
  rw [pow_mul 17 (512*d)] at hd
  have bad := (((one.pow k).add_right 1).dvd_iff (dvd_refl q)).mp hd
  rw [one_pow] at bad
  exact big.not_ge (Nat.le_of_dvd (by decide) bad)

theorem aml_third {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (large : 17 ≤ padicValNat 2 n) (sm : 17 ∈ S) :
    ¬68662273 ∣ crdPower n 17+1 := by
  have level := deu_lift D large (mem_erase.mpr ⟨by decide,sm⟩)
  exact aml_odd (q := 68662273) (d := 67053) (by decide) level ⟨33526,rfl⟩
    (aml_power (q := 68662273) (d := 67053) (f := 26) (by decide) (by decide +kernel))

#print axioms aml_power
#print axioms aml_odd
#print axioms aml_third

end FiveSeedForest
