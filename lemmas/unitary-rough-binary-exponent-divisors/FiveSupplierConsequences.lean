import FiveSupplierSeeds

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- No assumptions on previously sieved binary exponent classes are needed. -/
theorem binary_residue_unconditional {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) : padicValNat 2 n%4=2 := by
  have noodd : ¬Odd (padicValNat 2 n) := fun odd =>
    no_103_when_five_two_mod_four h hs res (force_103 h hs (odd_binary_source h hs odd) big large)
  have nofour : ¬4∣padicValNat 2 n := by
    intro four
    obtain ⟨p,_,_,_,notbin,_,_,only⟩ := internal_supplier h hs res big large
    obtain ⟨hP,_,E⟩ := setup h hs
    obtain ⟨_,s2,_,_,_,_,_,_⟩ := facts hP (hK5 _) E
    obtain ⟨q,t,qp,rem,_,qd,_,_,_,_,_,_,_,_⟩ := EvenFiveCompanion.companion h hs four
    have qm := s2 q qp (by omega) (by simp only [Finset.mem_singleton];omega) qd
    exact notbin (only q qm (by omega) ▸ qd)
  rw [Nat.odd_iff] at noodd
  omega

private theorem one_mod_four {q b e : ℕ} (qp : q.Prime) (q2 : q≠2) (ev : 2∣e)
    (dv : q∣b^e+1) : q%4=1 := by
  obtain ⟨t,rfl⟩ := ev
  have dv' : q∣(b^t)^(2^1)+1 := by rwa [Nat.mul_comm 2 t,pow_mul] at dv
  obtain ⟨u,eu⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 dv'
  change q=u*4+1 at eu
  omega

theorem seed_primes_one_mod_twelve {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5)
    (qp : q.Prime) (q2 : q≠2) (q5 : q≠5)
    (seed : q∣2^(padicValNat 2 n)+1 ∨ q∣5^n.factorization 5+1) : q%12=1 := by
  obtain ⟨p,_,_,_,notbin,notfive,_,only⟩ := internal_supplier h hs res big large
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,s2,_,_,_,_,s7,_⟩ := facts hP (hK5 _) E
  have bin := binary_residue_unconditional h hs res big large
  have pos : q∈simple n := seed.elim (s2 q qp q2 (by simpa using q5)) (fun dv =>
    s7 q qp q2 (by simpa using q5) (by simpa only [Nat.add_comm 1] using dv))
  have four : q%4=1 := seed.elim (one_mod_four qp q2 (by omega : 2∣padicValNat 2 n)) (one_mod_four qp q2 (by omega : 2∣n.factorization 5))
  have nz : ¬3∣q := by
    intro d;have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d;omega
  have nedge : ¬3∣q+1 := by
    intro edge;have eq := only q pos edge
    subst q;exact seed.elim notbin notfive
  have three : q%3=1 := by omega
  have check : ∀ i : Fin 12, i.val%4=1 → i.val%3=1 → i.val=1 := by decide
  apply check ⟨q%12,Nat.mod_lt _ (by decide)⟩
  · simpa only [Nat.mod_mod_of_dvd q (by decide : 4∣12)] using four
  · simpa only [Nat.mod_mod_of_dvd q (by decide : 3∣12)] using three

private theorem rdiv {m d : ℕ} (mr : m%4=2) (doff : Odd d) (dm : d∣m) :
    2^(2*d)+1∣2^m+1 := by
  obtain ⟨k,rfl⟩ := dm
  have od := Nat.odd_iff.mp doff
  have md := Nat.mul_mod d k 4
  have kr : k%4=2 := by
    have dr : d%4=1 ∨ d%4=3 := by omega
    rcases dr with d1|d3
    · rw [d1] at md;omega
    · rw [d3] at md;omega
  have eq : d*k=(2*d)*(2*(k/4)+1) := calc
    d*k = d*(4*(k/4)+2) := congrArg (d*·) (by omega)
    _ = _ := by ring
  conv_rhs => rw [eq,pow_mul]
  simpa only [one_pow] using (show Odd (2*(k/4)+1) from ⟨k/4,rfl⟩).nat_add_dvd_pow_add_pow (2^(2*d)) 1

/-- Every prime witness from an odd divisor of m must respect the seed constraint. -/
theorem binary_divisor_obstruction {n d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5)
    (odd : Odd d) (qp : q.Prime) (q2 : q≠2) (q5 : q≠5)
    (qr : q%12≠1) (qd : q∣2^(2*d)+1) : ¬d∣padicValNat 2 n := by
  intro dm
  exact qr (seed_primes_one_mod_twelve h hs res big large qp q2 q5
    (Or.inl (qd.trans (rdiv (binary_residue_unconditional h hs res big large) odd dm))))

end FiveLeafProduct
