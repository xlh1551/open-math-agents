import OddBinaryModularTrace
namespace OddBinaryIndices

structure PowerWitness (a k r p : ℕ) : Prop where
  valid : a^k ≡ r [MOD p]

theorem certified_lucas {p a : ℕ} {fs : List (ℕ×ℕ)}
    (factors : p-1=(fs.map fun u => u.1^u.2).prod)
    (primes : ∀ u∈fs, Nat.Prime u.1)
    (full : PowerWitness a (p-1) 1 p)
    (short : ∀ u∈fs, ∃ r, PowerWitness a ((p-1)/u.1) r p ∧ ¬r ≡ 1 [MOD p]) : p.Prime := by
  apply lucas_modular_trace factors primes full.valid
  intro u hu eq
  obtain ⟨r,hr,ne⟩ := short u hu
  exact ne (hr.valid.symm.trans eq)
end OddBinaryIndices
