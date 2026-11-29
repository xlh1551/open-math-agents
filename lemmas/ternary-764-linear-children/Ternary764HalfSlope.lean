import Ternary764LinearChild
open Finset
namespace Ternary764
private lemma prod_le_primorial {U : Finset ℕ} {m : ℕ} (pr : ∀r∈U, Nat.Prime r)
    (small : ∀r∈U,r≤m) : (∏r∈U,r)≤4^m := by
  have sub : U ⊆ (Finset.range (m+1)).filter Nat.Prime := fun r rm =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := small r rm;omega),pr r rm⟩
  exact (Nat.le_of_dvd (primorial_pos m) (Finset.prod_dvd_prod_of_subset _ _ id sub)).trans (primorial_le_four_pow m)

theorem trimmed_child {t d k b T M : ℕ} {S : Finset ℕ} (odd : Odd d)
    (H : Completion (binarySeed t d) k S) (bb : 2≤b) (threshold : 2^b≤T)
    (cut : 2*T*(b-1)+(1211+2*M)*b ≤ (8*2^t*d)*(b-1)) :
    ∃ q∈S, ∃ r∈S, q.Prime ∧ r.Prime ∧ M<r ∧ r<q ∧ T<q ∧ q∣binarySeed t d ∧ r∣q+1 := by
  let X := binarySeed t d
  let R := X.primeFactors.filter (fun q => T<q)
  let L := X.primeFactors.filter (fun q => ¬T<q)
  have allq {q : ℕ} (qm : q∈X.primeFactors) : 3<q ∧ q%4=1 := by
    have pp := Nat.prime_of_mem_primeFactors qm
    have dv := root_progression odd pp (Nat.dvd_of_mem_primeFactors qm)
    have four : 16∣q-1 := (show 16∣2^(t+4) by rw [pow_add];exact dvd_mul_left ..).trans dv
    have := pp.two_le
    omega
  have inR {q : ℕ} (qm : q∈R) := (Finset.mem_filter.mp qm).1
  have sub : R⊆S := fun q qm => binary_member H (Nat.prime_of_mem_primeFactors (inR qm)) (allq (inR qm)).1
    (Nat.dvd_of_mem_primeFactors (inR qm))
  have one : ∀q∈R, q%4=1 := fun _ qm => (allq (inR qm)).2
  have split : (∏q∈R,q)*(∏q∈L,q)=X :=
    (Finset.prod_filter_mul_prod_filter_not ..).trans (Nat.prod_primeFactors_of_squarefree (root_squarefree odd H))
  have low := prod_le_primorial (U:=L) (fun q qm => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp qm).1)
    (fun q qm => Nat.le_of_not_gt (Finset.mem_filter.mp qm).2)
  have bound := descendant_product (b:=b) H sub one (fun q qm => threshold.trans (Nat.le_of_lt (Finset.mem_filter.mp qm).2))
  have big : ∃ r∈children R,M<r := by
    by_contra! no
    have ordinary := prod_le_primorial (U:=children R) (fun q qm => Nat.prime_of_mem_primeFactors qm) no
    have mixed : (3^764*(∏r∈children R,r))≤2^(1211+2*M) := by
      simpa only [pow_add,pow_mul,show 2^2=4 by decide] using Nat.mul_le_mul (show 3^764≤2^1211 by decide +kernel) ordinary
    have upper := Nat.mul_le_mul (bound.trans (Nat.pow_le_pow_left mixed b)) (Nat.pow_le_pow_left low (b-1))
    rw [←mul_pow,split] at upper
    have normal : (2^(1211+2*M))^b*(4^T)^(b-1)=2^(2*T*(b-1)+(1211+2*M)*b) := by
      rw [pow_add (2:ℕ) (2*T*(b-1)) ((1211+2*M)*b),pow_mul (2:ℕ) (2*T),pow_mul (2:ℕ) 2,pow_mul (2:ℕ) (1211+2*M)]
      rw [show 2^2=4 by decide,Nat.mul_comm]
    rw [normal] at upper
    have powb := Nat.pow_le_pow_right (by decide : 0<2) cut
    rw [pow_mul (2:ℕ) (8*2^t*d) (b-1)] at powb
    have strict := Nat.pow_lt_pow_left (show 2^(8*2^t*d)<X by dsimp [X,binarySeed];omega) (show b-1≠0 by omega)
    exact (not_le_of_gt strict) (upper.trans powb)
  obtain ⟨r,rm,rb⟩ := big
  obtain ⟨rp,rt,rs,q,qm,edge⟩ := child_edge H sub one rm
  have qp := Nat.prime_of_mem_primeFactors (inR qm)
  have even : 2*((q+1)/2)=q+1 := by have := one q qm;omega
  have dhalf : r∣(q+1)/2 := by
    rw [←even] at edge
    exact (rp.dvd_mul.mp edge).resolve_left (by intro dd;have := Nat.le_of_dvd (by decide : 0<2) dd;omega)
  have sz := Nat.le_of_dvd (show 0<(q+1)/2 by have := qp.two_le;omega) dhalf
  exact ⟨q,sub qm,r,rs,qp,rp,rb,by have := qp.two_le;omega,(Finset.mem_filter.mp qm).2,Nat.dvd_of_mem_primeFactors (inR qm),edge⟩
end Ternary764
