import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
namespace FermatIndexClosure

/-- Modular powering by repeated squaring using at most fuel binary digits. -/
def power (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1%m
  | fuel+1, k, m =>
    if k=0 then 1%m else
    let t := power a fuel (k/2) m
    let sq := t*t%m
    if k%2=0 then sq else a*sq%m

theorem power_eq {a fuel k m : ℕ} (bound : k<2^fuel) : power a fuel k m=a^k%m := by
  induction fuel generalizing k with
  | zero =>
    have hk : k=0 := by simpa using bound
    subst k
    rfl
  | succ f ih =>
    by_cases z : k=0
    · subst k; simp [power]
    have b : k/2<2^f := by rw [pow_succ] at bound; omega
    simp only [power,if_neg z,ih b,Nat.mod_mul_mod,Nat.mul_mod_mod]
    split_ifs with ev
    · have eq : k=k/2+k/2 := by omega
      conv_rhs => lhs; rw [eq,pow_add]
    · have eq : k=(k/2+k/2)+1 := by omega
      conv_rhs => lhs; rw [eq,pow_succ,pow_add,Nat.mul_comm _ a]

theorem prime_certificate {p a fuel : ℕ} {fs : List (ℕ×ℕ)}
    (bound : p-1<2^fuel)
    (fac : p-1=(fs.map fun u => u.1^u.2).prod)
    (primeFactors : ∀ u∈fs, Nat.Prime u.1)
    (full : power a fuel (p-1) p=1%p)
    (short : fs.all (fun u => decide (power a fuel ((p-1)/u.1) p≠1%p))=true) : p.Prime := by
  have convert {k : ℕ} (hk : k≤p-1) :
      (a:ZMod p)^k=1 ↔ power a fuel k p=1%p := by
    rw [power_eq (hk.trans_lt bound)]
    rw [←Nat.cast_pow,←Nat.cast_one (R:=ZMod p),ZMod.natCast_eq_natCast_iff']
  apply lucas_primality p (a:ZMod p) ((convert le_rfl).mpr full)
  intro q hq hd hp
  rw [fac] at hd
  obtain ⟨v,vm,divis⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp vm
  have eq := (Nat.prime_dvd_prime_iff_eq hq (primeFactors u um)).mp (hq.dvd_of_dvd_pow divis)
  subst q
  exact (of_decide_eq_true (List.all_eq_true.mp short u um)) ((convert (Nat.div_le_self ..)).mp hp)

#print axioms prime_certificate
end FermatIndexClosure
