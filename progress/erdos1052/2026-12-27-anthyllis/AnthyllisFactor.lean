import AnthyllisBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n a b q u : ℕ} {S : Finset ℕ}

-- The mod-nine observation from TwigResidue.twig_mod.
theorem aty_mod (res : a%6=5) (eq : 2^a+1=3*u) : u%3=2 := by
  have r : 2^a%9=5 := by
    conv => lhs;arg 1;arg 2;rw [show a=6*(a/6)+5 by omega]
    rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  omega

-- Extend TwigResidue.twig_index to every divisor a of the shifted exponent.
theorem aty_strip (D : Data n S) (qp : q.Prime) (qb : 3≤q)
    (eq : 2^padicValNat 2 n+1=3*q) (split : padicValNat 2 n=b+2)
    (ob : Odd b) (dv : a∣b) (res : a%6=5) : 5∣a := by
  have oa := ob.of_dvd_nat dv
  have three : 3∣2^a+1 := by simpa only [one_pow] using oa.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨u,hu⟩ := three
  have child := aty_child eq split ob dv
  rw [hu] at child
  have uq := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) child
  obtain ⟨p,pp,pu,pr⟩ := exists_prime_mod3 u (aty_mod res hu)
  have hit : p∣2^a+1 := by rw [hu];exact dvd_mul_of_dvd_right pu _
  have p2 : p≠2 := by
    rintro rfl
    have := dvd_pow_self 2 (show a≠0 by omega)
    omega
  have pn := aty_successor D qp qb eq pp p2 (pu.trans uq)
  have pm : p∈S := Classical.byContradiction fun out => bad_residue D pp p2 pr out pn
  have idx := index_order oa hit
  have alt : p=11 ∨ p=17 ∨ p=41 ∨ p=53 := by
    rcases D.shape with e|e <;> rw [e] at pm <;> simp only [mem_insert,mem_singleton] at pm <;> omega
  rcases alt with rfl|rfl|rfl|rfl
  · rwa [order_11] at idx
  all_goals first | rw [order_17] at idx | rw [order_41] at idx | rw [order_53] at idx
  all_goals omega

-- As in BirchIndex.birch_five, 251 excludes a second factor of five.
theorem aty_no_square (D : Data n S) (qp : q.Prime) (qb : 3≤q)
    (eq : 2^padicValNat 2 n+1=3*q) (split : padicValNat 2 n=b+2)
    (ob : Odd b) : ¬25∣b := by
  intro dv
  have hit := dvd_trans (by decide : 251∣2^25+1) (aty_child eq split ob dv)
  have part := (by decide : Nat.Coprime 251 3).dvd_of_dvd_mul_left hit
  have pp : Nat.Prime 251 := by decide
  have out : 251∉S := by rcases D.shape with e|e <;> rw [e] <;> simp
  exact bad_residue D pp (by decide) (by decide) out (aty_successor D qp qb eq pp (by decide) part)

#print axioms aty_mod
#print axioms aty_strip
#print axioms aty_no_square

end FiveSeedForest
