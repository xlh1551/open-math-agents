import FermatQuinaryTerminals

namespace FermatSuccessor

/-- Check every possible positive a through k at e=2k. -/
private def row (k : ℕ) : Bool :=
  let v := 5^(2*k)+1
  (List.range k).all (fun j => v%(2*5^(j+1)-1) != 0)

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 400 in
set_option maxHeartbeats 1600000 in
private theorem table : (List.range 156).all row=true := by decide +kernel

/-- The first even five-exponent at which a prime of the form
2·5^a−1 can divide 5^e+1 is exactly 312. -/
theorem first_quinary_terminal {s a e : ℕ} (sp : s.Prime) (pure : s+1=2*5^a)
    (seed : s∣5^e+1) (even : Even e) : 312≤e := by
  by_contra! low
  have ap : 0<a := by by_contra! no; rw [Nat.eq_zero_of_le_zero no,pow_zero] at pure; have := sp.two_le; omega
  have size := quinary_size sp pure seed
  have gp := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a e) ap
  have le := Nat.le_mul_of_pos_right (2*a) gp
  obtain ⟨k,rfl⟩ := even_iff_two_dvd.mp even
  have val := List.all_eq_true.mp table k (List.mem_range.mpr (by omega))
  obtain ⟨j,aj⟩ := Nat.exists_eq_succ_of_ne_zero ap.ne'
  change a=j+1 at aj
  have small : j<k := by omega
  have rowdef : (List.range k).all (fun j => (5^(2*k)+1)%(2*5^(j+1)-1) != 0)=true := val
  have bad := List.all_eq_true.mp rowdef j (List.mem_range.mpr small)
  have ident : 2*5^(j+1)-1=s := by rw [←aj]; omega
  rw [ident,Nat.mod_eq_zero_of_dvd seed] at bad
  contradiction

#print axioms first_quinary_terminal
end FermatSuccessor
