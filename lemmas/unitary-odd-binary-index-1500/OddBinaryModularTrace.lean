import OddBinaryIndexRules
namespace OddBinaryIndices
/-- Append one base-sixteen digit to a certified modular exponent. -/
theorem append_digit {a m k z t v : ℕ} (prev : a^k ≡ z [MOD m])
    (step : z^16*a^t ≡ v [MOD m]) : a^(k*16+t) ≡ v [MOD m] := by
  rw [pow_add,pow_mul]
  exact ((prev.pow 16).mul (Nat.ModEq.refl _)).trans step

def digitsValue (k : ℕ) : List (ℕ×ℕ) → ℕ
  | [] => k
  | d::ds => digitsValue (k*16+d.1) ds

def digitsEnd (z : ℕ) : List (ℕ×ℕ) → ℕ
  | [] => z
  | d::ds => digitsEnd d.2 ds

def validDigits (a m z : ℕ) : List (ℕ×ℕ) → Bool
  | [] => true
  | d::ds => decide (z^16*a^d.1 ≡ d.2 [MOD m]) && validDigits a m d.2 ds

theorem verified_digits {a m k z : ℕ} (ds : List (ℕ×ℕ)) (start : a^k≡z [MOD m])
    (valid : validDigits a m z ds=true) :
    a^(digitsValue k ds) ≡ digitsEnd z ds [MOD m] := by
  induction ds generalizing k z with
  | nil => exact start
  | cons d ds ih =>
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp valid
    exact ih (append_digit start (of_decide_eq_true step)) rest

theorem digit_trace {a m k v : ℕ} (ds : List (ℕ×ℕ)) (exp : digitsValue 0 ds=k)
    (last : digitsEnd 1 ds=v) (valid : validDigits a m 1 ds=true) : a^k≡v [MOD m] := by
  rw [←exp,←last]
  exact verified_digits ds (by rw [pow_zero]) valid

theorem lucas_modular_trace {p a : ℕ} {fs : List (ℕ×ℕ)}
    (factors : p-1=(fs.map fun u => u.1^u.2).prod)
    (primes : ∀ u∈fs, Nat.Prime u.1)
    (full : a^(p-1) ≡ 1 [MOD p])
    (short : ∀ u∈fs, ¬a^((p-1)/u.1) ≡ 1 [MOD p]) : p.Prime := by
  have cast {k : ℕ} : (a:ZMod p)^k=1 ↔ a^k≡1 [MOD p] := by
    rw [←Nat.cast_pow,←Nat.cast_one (R:=ZMod p),ZMod.natCast_eq_natCast_iff']
    rfl
  apply lucas_primality p (a:ZMod p) (cast.mpr full)
  intro q qp div bad
  rw [factors] at div
  obtain ⟨v,vm,qd⟩ := (Prime.dvd_prod_iff qp.prime).mp div
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp vm
  have eq := (Nat.prime_dvd_prime_iff_eq qp (primes u um)).mp (qp.dvd_of_dvd_pow qd)
  subst q
  exact short u um (cast.mp bad)
end OddBinaryIndices
