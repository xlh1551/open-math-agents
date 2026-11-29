import Ternary764DescendantProduct
open Finset
namespace Ternary764

def binarySeed (t d : ℕ) := 2^(8*2^t*d)+1

theorem root_progression {t d q : ℕ} (odd : Odd d) (qp : q.Prime) (hit : q∣binarySeed t d) :
    2^(t+4)∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  have dp : 0<d := by have := Nat.odd_iff.mp odd;omega
  have ep : 0<8*2^t*d := by positivity
  have q2 : q≠2 := by
    rintro rfl
    have := dvd_pow_self 2 ep.ne'
    unfold binarySeed at hit
    omega
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  simp only [binarySeed,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at z
  let g := (2:ZMod q)^d
  have ex : d*2^(t+3)=8*2^t*d := by rw [pow_add];ring
  have neg : g^(2^(t+3))=-1 := by dsimp [g];rw [←pow_mul,ex];linear_combination z
  have order : orderOf (g^(2^(t+3)))=2*1 := by
    rw [neg];simp [orderOf_neg_one,ringChar.eq (ZMod q) q,q2]
  have full := EvenFiveOrders.lift_order g (t+3) 1 order
  have nz : (2:ZMod q)≠0 := fun eq => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using eq)))
  have gd : g≠0 := pow_ne_zero _ nz
  simpa only [full,Nat.mul_one] using ZMod.orderOf_dvd_card_sub_one gd

private lemma root_data {t d q : ℕ} (odd : Odd d) (qp : q.Prime) (dv : q∣binarySeed t d) :
    3<q ∧ q%4=1 ∧ 2^(t+4)≤q := by
  have pr := root_progression odd qp dv
  have pos : 0<q-1 := by have := qp.two_le;omega
  have low := Nat.le_of_dvd pos pr
  have four : 4∣q-1 := (show 4∣2^(t+4) by rw [pow_add];exact (show 4∣2^4 by decide).trans (dvd_mul_left ..)).trans pr
  have high := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t+4 by omega)
  norm_num at high
  omega

theorem root_squarefree {t d k : ℕ} {S : Finset ℕ} (odd : Odd d)
    (H : Completion (binarySeed t d) k S) : Squarefree (binarySeed t d) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q qp sq
  have hit := (dvd_mul_right q q).trans sq
  exact no_square H qp (root_data odd qp hit).1 ((sq.trans (dvd_mul_right ..)).trans (dvd_mul_right ..))

theorem binary_child_product {t d k : ℕ} {S : Finset ℕ} (odd : Odd d)
    (H : Completion (binarySeed t d) k S) :
    (binarySeed t d)^(t+3) ≤ (3^764*∏r∈children (binarySeed t d).primeFactors,r)^(t+4) := by
  let R := (binarySeed t d).primeFactors
  have specs {q : ℕ} (qm : q∈R) := root_data odd (Nat.prime_of_mem_primeFactors qm) (Nat.dvd_of_mem_primeFactors qm)
  have sub : R⊆S := fun q qm => binary_member H (Nat.prime_of_mem_primeFactors qm) (specs qm).1 (Nat.dvd_of_mem_primeFactors qm)
  have bound := descendant_product H sub (fun _ qm => (specs qm).2.1) (fun _ qm => (specs qm).2.2)
  simpa only [R,Nat.prod_primeFactors_of_squarefree (root_squarefree odd H),show t+4-1=t+3 by omega] using bound

theorem binary_child_square {t d k : ℕ} {S : Finset ℕ} (odd : Odd d)
    (H : Completion (binarySeed t d) k S) :
    binarySeed t d ≤ (3^764*∏r∈children (binarySeed t d).primeFactors,r)^2 := by
  let R := (binarySeed t d).primeFactors
  have spec {q : ℕ} (qm : q∈R) := root_data odd (Nat.prime_of_mem_primeFactors qm) (Nat.dvd_of_mem_primeFactors qm)
  have sub : R⊆S := fun q qm => binary_member H (Nat.prime_of_mem_primeFactors qm) (spec qm).1 (Nat.dvd_of_mem_primeFactors qm)
  have bound := descendant_product (b:=2) H sub (fun _ qm => (spec qm).2.1) (fun q qm => (show 4≤q by have := (spec qm).1;omega))
  simpa only [R,Nat.prod_primeFactors_of_squarefree (root_squarefree odd H),show 2-1=1 by decide,pow_one] using bound

theorem binary_child_witness {t d k M : ℕ} {S : Finset ℕ} (odd : Odd d) (H : Completion (binarySeed t d) k S)
    (big : ∃ r∈children (binarySeed t d).primeFactors,M<r) :
    ∃ q∈S, ∃ r∈S, q.Prime ∧ r.Prime ∧ M<r ∧ r<q ∧ q∣binarySeed t d ∧ r∣q+1 := by
  let R := (binarySeed t d).primeFactors
  have spec {q : ℕ} (qm : q∈R) := root_data odd (Nat.prime_of_mem_primeFactors qm) (Nat.dvd_of_mem_primeFactors qm)
  have sub : R⊆S := fun q qm => binary_member H (Nat.prime_of_mem_primeFactors qm) (spec qm).1 (Nat.dvd_of_mem_primeFactors qm)
  obtain ⟨r,rm,rb⟩ := big
  obtain ⟨rp,rt,rs,q,qm,edge⟩ := child_edge H sub (fun _ qm => (spec qm).2.1) rm
  have qp := Nat.prime_of_mem_primeFactors qm
  have ro := rp.odd_of_ne_two (by omega)
  have qo := qp.odd_of_ne_two (by have := (spec qm).1;omega)
  have dhalf : r∣(q+1)/2 := by
    have even : 2*((q+1)/2)=q+1 := by have := Nat.odd_iff.mp qo;omega
    rw [←even] at edge
    exact (rp.dvd_mul.mp edge).resolve_left (by intro dd;have := Nat.le_of_dvd (by decide : 0<2) dd;omega)
  have sz := Nat.le_of_dvd (show 0<(q+1)/2 by have := qp.two_le;omega) dhalf
  exact ⟨q,sub qm,r,rs,qp,rp,rb,by have := qp.two_le;omega,Nat.dvd_of_mem_primeFactors qm,edge⟩
end Ternary764
