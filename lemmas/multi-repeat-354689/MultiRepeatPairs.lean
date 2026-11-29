import MultiRepeatProfile
namespace MultiRepeat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3)

/-- Compute b^(2^s) modulo m without creating the power. -/
def residue (b m : ℕ) : ℕ → ℕ
  | 0 => b % m
  | s+1 => (residue b m s)^2 % m

theorem residue_eq (b m s : ℕ) : residue b m s=b^(2^s)%m := by
  induction s with
  | zero => simp [residue]
  | succ s ih => rw [residue,ih,pow_succ (2:ℕ) s,pow_mul,←Nat.pow_mod]

theorem test {b m s : ℕ} : m∣b^(2^s)+1 ↔ (residue b m s+1)%m=0 := by
  rw [residue_eq,Nat.dvd_iff_mod_eq_zero]
  rw [Nat.mod_add_mod]

/-- Sufficient order of the base certifies primality of the proposed modulus. -/
theorem prime_of_test {b p s : ℕ} (odd : Odd p) (hp : 1<p) (small : p<(2^(s+1)+1)^2)
    (dv : p∣b^(2^s)+1) : p.Prime := by
  by_contra composite
  let r := p.minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have rd : r∣p := Nat.minFac_dvd p
  have r2 : r≠2 := fun eq => odd.not_two_dvd_nat (eq ▸ rd)
  have con := pred_multiple rp (Nat.two_pow_pos _) (order_at_half rp r2 (rd.trans dv))
  have bound := Nat.le_of_dvd (show 0<r-1 by have := rp.two_le;omega) con
  have ls := Nat.pow_le_pow_left (by omega : 2^(s+1)+1≤r) 2
  exact Nat.not_le_of_lt small (ls.trans (Nat.minFac_sq_le_self (by omega) composite))

theorem companion {X p : ℕ} (mod12 : X%12=1) (mod3 : p%3=2) (odd : Odd p)
    (div : p∣X+1) (once : ¬p^2∣X+1) :
    ∃ q : ℕ, q.Prime ∧ q%3=2 ∧ q≠2 ∧ q≠p ∧ q∣X+1 := by
  have two : 2∣X+1 := by omega
  obtain ⟨k,eq⟩ := (Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd two div
  have k3 : k%3=2 := by
    have m := congrArg (·%3) eq
    rw [Nat.mul_mod (2*p),Nat.mul_mod 2 p,mod3] at m
    norm_num at m
    omega
  obtain ⟨q,qp,qk,q3⟩ := exists_prime_mod3 k k3
  have q2 : q≠2 := by
    rintro rfl
    obtain ⟨l,hl⟩ := qk
    have h4 : 4∣X+1 := ⟨p*l,by rw [eq,hl];ring⟩
    omega
  have ne : q≠p := by
    rintro rfl
    obtain ⟨l,hl⟩ := qk
    exact once ⟨2*l,by rw [eq,hl];ring⟩
  exact ⟨q,qp,q3,q2,ne,qk.trans (eq ▸ dvd_mul_left ..)⟩

theorem base_mod {s : ℕ} (hs : 0<s) : 354689^(2^s)%12=1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [pow_succ',pow_mul]
  simpa only [Nat.ModEq,one_pow,show 1%12=1 by decide] using (show (354689:ℕ)^2 ≡ 1 [MOD 12] by decide).pow (2^k)

theorem repeated {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ev : ∀q∈n.primeFactors, q%3=2 → n.factorization q%2=0)
    (mem : p∈n.primeFactors) (p2 : p≠2) (p3 : p%3=2) : p∈S := by
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp mem
  have pos := pp.factorization_pos_of_dvd h.2.ne' pd
  have par := ev p mem p3
  exact (hS p).2 ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.2.ne').2 (by omega)⟩

theorem seed_pair {n p s u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ev : ∀q∈n.primeFactors, q%3=2 → n.factorization q%2=0)
    (mem : 354689∈n.primeFactors) (hs : 0<s) (hu : Odd u) (ex : n.factorization 354689=2^s*u)
    (pp : p.Prime) (p2 : p≠2) (p3 : p%3=2) (div : p∣354689^(2^s)+1) (once : ¬p^2∣354689^(2^s)+1) :
    ∃ q∈S, q≠p ∧ q%3=2 ∧ p∈S ∧ q∣354689^(2^s)+1 ∧
      orderOf (354689:ZMod p)=2^(s+1) ∧ orderOf (354689:ZMod q)=2^(s+1) := by
  obtain ⟨q,qp,q3,q2,ne,qd⟩ := companion (base_mod hs) p3 (pp.odd_of_ne_two p2) div once
  have lift := hu.nat_add_dvd_pow_add_pow (354689^(2^s)) 1
  simp only [one_pow,←pow_mul,←ex] at lift
  have pin := repeated h hS ev (source_mem h mem pp p2 (div.trans lift)) p2 p3
  have qin := repeated h hS ev (source_mem h mem qp q2 (qd.trans lift)) q2 q3
  exact ⟨q,qin,ne,q3,pin,qd,order_at_half pp p2 div,order_at_half qp q2 qd⟩

#print axioms seed_pair
end MultiRepeat
