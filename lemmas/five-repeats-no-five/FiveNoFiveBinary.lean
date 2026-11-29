import UnitaryBridgeParent
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
namespace FiveNoFive
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def Shape (S : Finset ℕ) : Prop := S={11,17,19,41,79} ∨ S={11,17,19,53,79}
structure Data (n : ℕ) (S : Finset ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  repeated : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n
  shape : Shape S
  residue : padicValNat 2 n % 6=1
  noFive : ¬5∣n
  simpleResidue : ∀ p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3≠2
  evenRepeated : ∀ z∈S, z%3=2 → n.factorization z%2=0
  witness : ∀ d : ℕ, d.Prime → d∣padicValNat 2 n → d%3=2 →
    ∃r∈S, r%3=2 ∧ r∣2^d+1

theorem simple {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (p2 : p≠2) (pn : p∣n) (ns : p∉S) : n.factorization p=1 := by
  have h := pp.factorization_pos_of_dvd D.perfect.2.ne' pn
  by_contra ne
  exact ns ((D.repeated p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization D.perfect.2.ne').mpr (by omega)⟩)

theorem shift {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pm : p∈n.primeFactors) :
    1+p^(n.factorization p)∣2*n := by
  simpa only [←prod_eq_two_mul D.perfect] using Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) pm

theorem seed {n : ℕ} {S : Finset ℕ} (D : Data n S) : 2^(padicValNat 2 n)+1∣2*n := by
  have h := shift D (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect D.perfect,D.perfect.2.ne'⟩)
  simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using h

theorem to_n {n q : ℕ} (qp : q.Prime) (q2 : q≠2) (dv : q∣2*n) : q∣n :=
  (qp.dvd_mul.mp dv).resolve_left fun bad => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp bad)

theorem bad_residue {n q : ℕ} {S : Finset ℕ} (D : Data n S) (qp : q.Prime)
    (q2 : q≠2) (r : q%3=2) (ns : q∉S) : ¬q∣n := by
  intro div
  exact D.simpleResidue q (Nat.mem_primeFactors.mpr ⟨qp,div,D.perfect.2.ne'⟩) q2 (simple D qp q2 div ns) r

theorem index_order {q m : ℕ} (mo : Odd m) (dv : q∣2^m+1) : orderOf (-2:ZMod q)∣m := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  apply orderOf_dvd_of_pow_eq_one
  rw [mo.neg_pow]
  linear_combination -z

private theorem compute_order (p k : ℕ) (pos : 0<k) (endPower : (-2:ZMod p)^k=1)
    (earlier : ∀j : Fin k, 0<j.val → (-2:ZMod p)^j.val≠1) : orderOf (-2:ZMod p)=k :=
  (orderOf_eq_iff pos).mpr ⟨endPower,fun j hj => earlier ⟨j,hj⟩⟩

theorem order_11 : orderOf (-2:ZMod 11)=5 := compute_order _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem order_17 : orderOf (-2:ZMod 17)=8 := compute_order _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem order_19 : orderOf (-2:ZMod 19)=9 := compute_order _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem order_41 : orderOf (-2:ZMod 41)=20 := compute_order _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem order_53 : orderOf (-2:ZMod 53)=52 := compute_order _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem order_79 : orderOf (-2:ZMod 79)=78 := compute_order _ _ (by decide) (by decide +kernel) (by decide +kernel)

theorem index_two {n d : ℕ} {S : Finset ℕ} (D : Data n S) (dp : d.Prime)
    (dd : d∣padicValNat 2 n) (dr : d%3=2) : d=5 := by
  have res := D.residue
  have mo : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have odd := mo.of_dvd_nat dd
  obtain ⟨r,rm,rr,div⟩ := D.witness d dp dd dr
  have idx := index_order odd div
  have alt : r=11 ∨ r=17 ∨ r=41 ∨ r=53 := by
    rcases D.shape with eq|eq <;> rw [eq] at rm <;> simp only [Finset.mem_insert,Finset.mem_singleton] at rm <;> omega
  rcases alt with rfl|rfl|rfl|rfl
  · rw [order_11] at idx
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_five dp).mp idx).symm
  all_goals first | rw [order_17] at idx | rw [order_41] at idx | rw [order_53] at idx
  all_goals have := Nat.odd_iff.mp odd; omega

theorem no_five_index {n : ℕ} {S : Finset ℕ} (D : Data n S) : ¬5∣padicValNat 2 n := by
  rintro ⟨b,hb⟩
  have res := D.residue
  rw [hb] at res
  obtain ⟨d,dp,dd,dr⟩ := exists_prime_mod3 b (by omega)
  have all : d∣padicValNat 2 n := hb ▸ dvd_mul_of_dvd_right dd 5
  obtain rfl := index_two D dp all dr
  obtain ⟨k,hk⟩ := dd
  rw [hk] at res hb
  have odd : Odd k := Nat.odd_iff.mpr (by omega)
  have lift := odd.nat_add_dvd_pow_add_pow (2^25) 1
  rw [←pow_mul,one_pow] at lift
  have ex : padicValNat 2 n=25*k := by omega
  rw [←ex] at lift
  have div := to_n (by norm_num1 : Nat.Prime 251) (by decide) (((by decide : 251∣2^25+1).trans lift).trans (seed D))
  apply bad_residue D (by norm_num1 : Nat.Prime 251) (by decide) (by decide) _ div
  rcases D.shape with eq|eq <;> rw [eq] <;> decide

theorem index_one_mod_six {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (dp : d.Prime) (dd : d∣padicValNat 2 n) : d%6=1 := by
  have res := D.residue
  have odd := (Nat.odd_iff.mpr (by omega) : Odd (padicValNat 2 n)).of_dvd_nat dd
  have dmod := Nat.odd_iff.mp odd
  have n3 : ¬3∣d := fun h => (show ¬3∣padicValNat 2 n by omega) (h.trans dd)
  have n2 : d%3≠2 := fun h => no_five_index D (index_two D dp dd h ▸ dd)
  omega

theorem repeated_avoids_seed {n z : ℕ} {S : Finset ℕ} (D : Data n S)
    (zm : z∈S) : ¬ z∣2^(padicValNat 2 n)+1 := by
  intro div
  have res := D.residue
  have idx := index_order (Nat.odd_iff.mpr (by omega) : Odd (padicValNat 2 n)) div
  have no5 := no_five_index D
  have alt : z=11 ∨ z=17 ∨ z=19 ∨ z=41 ∨ z=53 ∨ z=79 := by
    rcases D.shape with eq|eq <;> rw [eq] at zm <;> simp only [Finset.mem_insert,Finset.mem_singleton] at zm <;> tauto
  rcases alt with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rw [order_11] at idx | rw [order_17] at idx | rw [order_19] at idx | rw [order_41] at idx | rw [order_53] at idx | rw [order_79] at idx
  all_goals omega
end FiveNoFive
