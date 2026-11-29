import Ternary764LinearChild
open Finset
namespace Ternary764

theorem odd_budget {B k N : ℕ} {S : Finset ℕ} (H : Completion B k S) (pos : 0<N)
    (oddN : ¬2∣N) (dv : N∣B*(3^764+1)*∏q∈S,(q+1)) :
    N≤3^764*(∏r∈(ordCompl[3] N).primeFactors,r) := by
  let D := ordCompl[3] N
  have dd : D∣N := Nat.ordCompl_dvd N 3
  have sq : Squarefree D := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r rp rr
    have rd := (dvd_mul_right r r).trans rr
    have r2 : r≠2 := fun eq => oddN (eq ▸ rd.trans dd)
    have no3 : ¬3∣D := Nat.not_dvd_ordCompl Nat.prime_three pos.ne'
    have r3 : r≠3 := fun eq => no3 (eq ▸ rd)
    exact no_square H rp (by have := rp.two_le;omega) ((rr.trans dd).trans dv)
  have three : (3:ℕ).Coprime (∏q∈S,q) := Nat.coprime_prod_right_iff.mpr fun q qm =>
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun di => (show q≠3 by have := (H.primes q qm).2;omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (H.primes q qm).1).mp di).symm)
  have powdv := (Nat.ordProj_dvd N 3).trans (dv.trans H.divides)
  have stage := (three.pow_left (N.factorization 3)).dvd_of_dvd_mul_right powdv
  have bound := ((show Nat.Coprime 3 2 by decide).pow_left (N.factorization 3) |>.pow_right k).dvd_of_dvd_mul_left stage
  have eq := Nat.ordProj_mul_ordCompl_eq_self N 3
  change 3^N.factorization 3*D=N at eq
  change N ≤ 3^764 * ∏r∈D.primeFactors,r
  rw [Nat.prod_primeFactors_of_squarefree sq,←eq]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) bound)

/-- A chain of exactly n successor steps through S. Every step strictly decreases. -/
inductive Path (S : Finset ℕ) : ℕ → ℕ → ℕ → Prop where
  | nil {q : ℕ} : q∈S → Path S 0 q q
  | step {q r s n : ℕ} : q∈S → r<q → r∣q+1 → Path S n r s → Path S (n+1) q s

theorem next_or_twos {B k q M V : ℕ} {S : Finset ℕ} (H : Completion B k S) (qm : q∈S)
    (large : 2^V*3^764*4^M < q+1) :
    2^V∣q+1 ∨ ∃ r∈S, r.Prime ∧ M<r ∧ r<q ∧ r∣q+1 := by
  by_cases hit : 2^V∣q+1
  · exact Or.inl hit
  right
  let N := ordCompl[2] (q+1)
  let D := ordCompl[3] N
  have qpos : q+1≠0 := Nat.succ_ne_zero _
  have val : (q+1).factorization 2 < V := by
    by_contra! high
    exact hit ((Nat.prime_two.pow_dvd_iff_le_factorization qpos).mpr high)
  have nd : N∣q+1 := Nat.ordCompl_dvd (q+1) 2
  have np : 0<N := Nat.ordCompl_pos 2 qpos
  have two : ¬2∣N := Nat.not_dvd_ordCompl Nat.prime_two qpos
  have dd : D∣N := Nat.ordCompl_dvd N 3
  have three : ¬3∣D := Nat.not_dvd_ordCompl Nat.prime_three np.ne'
  have how := odd_budget H np two ((nd.trans (Finset.dvd_prod_of_mem (fun z : ℕ => z+1) qm)).trans (dvd_mul_left ..))
  have has : ∃ r∈D.primeFactors,M<r := by
    by_contra! small
    have sub : D.primeFactors⊆(Finset.range (M+1)).filter Nat.Prime := fun r rm =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := small r rm;omega),Nat.prime_of_mem_primeFactors rm⟩
    have bound := (Nat.le_of_dvd (primorial_pos M) (Finset.prod_dvd_prod_of_subset _ _ id sub)).trans (primorial_le_four_pow M)
    have le := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) val.le)
      (how.trans (Nat.mul_le_mul_left _ bound))
    have eq := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    change 2^(q+1).factorization 2*N=q+1 at eq
    rw [eq,←Nat.mul_assoc] at le
    exact (not_le_of_gt large) le
  obtain ⟨r,rm,rb⟩ := has
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rm
  have r2 : r≠2 := fun e => two (e ▸ rd.trans dd)
  have r3 : r≠3 := fun e => three (e ▸ rd)
  have rbig : 3<r := by have := rp.two_le;omega
  have dv := (rd.trans dd).trans nd
  have qo := (H.primes q qm).1.odd_of_ne_two (by have := (H.primes q qm).2;omega)
  have ifhalf : 2*((q+1)/2)=q+1 := by have := Nat.odd_iff.mp qo;omega
  have half := rp.dvd_mul.mp (ifhalf ▸ dv)
  have hdiv := half.resolve_left (by intro d; have := Nat.le_of_dvd (by decide : 0<2) d;omega)
  have hle := Nat.le_of_dvd (show 0<(q+1)/2 by have := (H.primes q qm).2;omega) hdiv
  exact ⟨r,child_member H qm rp rbig dv,rp,rb,by have := (H.primes q qm).2;omega,dv⟩

/-- An explicit bound for stopping a descent that avoids large powers of two. -/
def horizon (M V : ℕ) : ℕ → ℕ
  | 0 => M
  | n+1 => max M (2^V * 3^764 * 4^(horizon M V n))

theorem descent {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) (M V : ℕ)
    (n q : ℕ) (qm : q∈S) (start : horizon M V n < q) :
    (∃ r, M<r ∧ Path S n q r) ∨ (∃ j<n, ∃ r, M<r ∧ 2^V∣r+1 ∧ Path S j q r) := by
  induction n generalizing q with
  | zero => exact Or.inl ⟨q,start,Path.nil qm⟩
  | succ n ih =>
    have limit : 2^V*3^764*4^(horizon M V n)<q+1 := Nat.lt_succ_of_lt ((le_max_right ..).trans_lt start)
    rcases next_or_twos H qm limit with tw | ⟨r,rm,rp,rb,rq,rd⟩
    · exact Or.inr ⟨0,Nat.zero_lt_succ _,q,(le_max_left ..).trans_lt start,tw,Path.nil qm⟩
    · rcases ih r rm rb with ⟨s,sz,walk⟩ | ⟨j,jl,s,sz,dy,walk⟩
      · exact Or.inl ⟨s,sz,Path.step qm rq rd walk⟩
      · exact Or.inr ⟨j+1,by omega,s,sz,dy,Path.step qm rq rd walk⟩

theorem arbitrarily_deep_or_dyadic (n M V : ℕ) : ∃ P : ℕ, ∀ t d k : ℕ, Odd d → P<d →
    ∀ S : Finset ℕ, Completion (binarySeed t d) k S →
      ∃ q, q∣binarySeed t d ∧
      ((∃ r, M<r ∧ Path S (n+1) q r) ∨
       (∃ j≤n, ∃ r, M<r ∧ 2^V∣r+1 ∧ Path S (j+1) q r)) := by
  obtain ⟨P,hP⟩ := unbounded_children (horizon M V n)
  refine ⟨P,?_⟩
  intro t d k odd above S H
  obtain ⟨q,qm,r,rm,_,_,big,rq,qd,rd⟩ := hP t d k odd above S H
  refine ⟨q,qd,?_⟩
  rcases descent H M V n r rm big with ⟨s,sz,walk⟩|⟨j,jl,s,sz,dy,walk⟩
  · exact Or.inl ⟨s,sz,Path.step qm rq rd walk⟩
  · exact Or.inr ⟨j,by omega,s,sz,dy,Path.step qm rq rd walk⟩
end Ternary764
