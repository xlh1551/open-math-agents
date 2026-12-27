import AphelandraBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t r Q : ℕ} {S : Finset ℕ}

theorem aph_order (tp : t.Prime) (ot : Odd t) (pr : r.Prime)
    (ne : r≠3) (dv : r∣2^t+1) : orderOf (-2:ZMod r)=t ∧ 2*t<r := by
  let : Fact r.Prime := ⟨pr⟩
  have r2 : r≠2 := by
    rintro rfl
    have := dvd_pow_self 2 tp.ne_zero
    omega
  have diff : (-2:ZMod r)≠1 := by
    intro eq
    have zero : ((3:ℕ):ZMod r)=0 := by push_cast;linear_combination -eq
    exact ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp zero))
  have ord : orderOf (-2:ZMod r)=t :=
    ((Nat.dvd_prime tp).mp (index_order ot dv)).resolve_left (mt orderOf_eq_one_iff.mp diff)
  have nz : (-2:ZMod r)≠0 := by
    intro h
    have zero : ((2:ℕ):ZMod r)=0 := by push_cast;linear_combination -h
    exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp zero))
  have div : t∣r-1 := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  obtain ⟨k,hk⟩ := div
  have hr := Nat.odd_iff.mp (pr.odd_of_ne_two r2)
  have hb := pr.two_le
  have ht := Nat.odd_iff.mp ot
  have k2 : 2≤k := by
    by_contra! h
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp only [mul_zero,mul_one] at hk <;> omega
  have le := Nat.mul_le_mul_left t k2
  exact ⟨ord,by omega⟩

theorem aph_factor (D : Data n S) (seed : AphSeed n S t) (tp : t.Prime) (ot : Odd t)
    (eq : 2^t+1=3*Q) (pr : r.Prime) (dv : r∣Q) :
    r∈forest (ordinary n S) (2^padicValNat 2 n+1) ∧ orderOf (-2:ZMod r)=t ∧ 2*t<r := by
  have div : r∣2^t+1 := by rw [eq];exact dvd_mul_of_dvd_right dv _
  have ne : r≠3 := by
    rintro rfl
    apply Nat.squarefree_iff_prime_squarefree.mp (aph_squarefree D seed tp.pos) 3 Nat.prime_three
    rw [eq]
    exact Nat.mul_dvd_mul_left 3 dv
  exact ⟨seed.inside r pr div,aph_order tp ot pr ne div⟩

#print axioms aph_order
#print axioms aph_factor

end FiveSeedForest
