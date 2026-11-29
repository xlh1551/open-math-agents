import Ternary764HalfSlope
open Finset
namespace Ternary764

theorem asymptotic_child (K L : ℕ) : ∃ A₀ : ℕ, ∀ t d k : ℕ, Odd d → A₀≤8*2^t*d →
    ∀ S : Finset ℕ, Completion (binarySeed t d) k S →
    ∃ q∈S, ∃ r∈S, q.Prime ∧ r.Prime ∧ (8*2^t*d)*K < 2*(K+1)*r ∧ r<q ∧
      L<q ∧ q∣binarySeed t d ∧ r∣q+1 := by
  let b := 2*(K+1)
  let T := max (2^b) L
  refine ⟨2*T*(b-1)+1211*b,?_⟩
  intro t d k odd large S H
  let a := 8*2^t*d
  let M := (a*K)/b
  have denom : 0<b := by dsimp [b];omega
  have remn : M*b≤a*K := Nat.div_mul_le_self .. 
  have cut : 2*T*(b-1)+(1211+2*M)*b≤a*(b-1) := by
    have db : b-1=2*K+1 := by dsimp [b];omega
    have le : 2*T*(b-1)+1211*b≤a := large
    calc
      _ = (2*T*(b-1)+1211*b)+2*(M*b) := by ring
      _ ≤ a+2*(a*K) := Nat.add_le_add le (Nat.mul_le_mul_left _ remn)
      _ = a*(b-1) := by rw [db];ring
  obtain ⟨q,qm,r,rm,qp,rp,big,rq,above,qd,rd⟩ := trimmed_child odd H (by dsimp [b];omega : 2≤b) (le_max_left _ L) cut
  have gt := (Nat.div_lt_iff_lt_mul denom).mp big
  exact ⟨q,qm,r,rm,qp,rp,by simpa only [Nat.mul_comm r b] using gt,rq,(le_max_right _ _).trans_lt above,qd,rd⟩

private theorem child_not_binary {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) {q r : ℕ} (qm : q∈S)
    (rp : r.Prime) (rb : 3<r) (rd : r∣q+1) : ¬r∣B := by
  intro bad
  exact no_square H rp rb (Nat.mul_dvd_mul (bad.trans (dvd_mul_right ..))
    (rd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) qm)))

theorem primitive_child (K t : ℕ) : ∃ P : ℕ, ∀ d k : ℕ, Odd d → P<d →
    ∀ S : Finset ℕ, Completion (binarySeed t d) k S →
    ∃ q∈S, ∃ r∈S, q.Prime ∧ r.Prime ∧ (8*2^t*d)*K<2*(K+1)*r ∧ r<q ∧
      q∣binarySeed t d / binarySeed t 1 ∧ ¬q∣binarySeed t 1 ∧
      r∣q+1 ∧ ¬r∣binarySeed t d ∧ ¬r∣3^764+1 := by
  obtain ⟨A,hA⟩ := asymptotic_child K (binarySeed t 1)
  refine ⟨A,?_⟩
  intro d k odd large S H
  have ge : d≤8*2^t*d := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨q,qm,r,rm,qp,rp,ineq,rq,above,qd,rd⟩ := hA t d k odd (Nat.le_trans large.le ge) S H
  have Fpos : 0<binarySeed t 1 := Nat.succ_pos _
  have nf : ¬q∣binarySeed t 1 := fun dv => (not_le_of_gt above) (Nat.le_of_dvd Fpos dv)
  have ff := odd.nat_add_dvd_pow_add_pow (2^(8*2^t)) 1
  rw [one_pow,←pow_mul] at ff
  have dv : binarySeed t 1 ∣ binarySeed t d := by simpa only [binarySeed,mul_one] using ff
  have mul := Nat.div_mul_cancel dv
  have divs := qp.dvd_mul.mp (show q∣binarySeed t d / binarySeed t 1 * binarySeed t 1 by rwa [mul])
  have rb := (H.primes r rm).2
  exact ⟨q,qm,r,rm,qp,rp,ineq,rq,divs.resolve_right nf,nf,rd,child_not_binary H qm rp rb rd,child_not_seed H qm rp rb rd⟩
end Ternary764
