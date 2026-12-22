import HibiscusTiny

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_extra (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (dvd : F.value∣2^e+1) (eq : e+1=4*F.cost m) (pm : p∈F.leaves) (ne : p≠m) :
    2*F.cost m+3≤F.width := by
  obtain ⟨me,mh,mo⟩ := nettle_leaf F (nettle_least F mm least)
  obtain ⟨pe,_,po⟩ := nettle_leaf F pm
  have gt : F.cost m<F.cost p := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (by have := least p (mem_filter.mp pm).1;omega)
  have nr : m∉F.roots := by
    intro root
    have dm := dvd_trans (show m∣F.value from dvd_prod_of_mem (fun i : ℕ => i) root) dvd
    have dv := dvd_mul_of_dvd_left dm 2
    rw [add_mul,mul_comm (2^e),←pow_succ',eq,mul_comm 4,pow_mul] at dv
    have z : m ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl m)
    have md : 2^F.cost m ≡ 1 [MOD m] := by rw [←me];exact z.add_right 1
    have dd : m∣3 := Nat.modEq_zero_iff_dvd.mp (((md.pow 4).add_right (1*2)).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr dv))
    have := Nat.le_of_dvd (by decide : 0<3) dd
    have := Nat.pow_le_pow_right (by decide : 0<2) mh
    omega
  obtain ⟨z,zm,kid⟩ := mem_biUnion.mp (show m∈F.nodes.biUnion F.kids from
    by_contra fun no => nr (mem_sdiff.mpr ⟨mm,no⟩))
  have nz : z∉({p,m}:Finset ℕ) := by
    rw [mem_insert,mem_singleton]
    have zne : z≠p := by rintro rfl;rw [(mem_filter.mp pm).2] at kid;exact notMem_empty _ kid
    have := nettle_decrease F zm kid
    omega
  have sub : insert z ({p,m}:Finset ℕ)⊆F.nodes :=
    insert_subset zm (insert_subset (mem_filter.mp pm).1 (singleton_subset_iff.mpr mm))
  have cost : ∑x∈insert z ({p,m}:Finset ℕ),F.cost x ≤ F.width :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert nz,sum_pair ne] at cost
  have := F.positive z zm
  have := Nat.odd_iff.mp mo
  have := Nat.odd_iff.mp po
  omega

theorem hibiscus_impossible (large : 10≤h) (ht : e+1=4*h) (gap : 7≤u) (ha : j=a+u)
    (split : e=a+j) (sharp : min u h+2*h≤j+3)
    (bd : u^2<(2*e-u)*(e+4-4*h)) : False := by
  have le : 2*h≤u+5 := by omega
  rw [show e+4-4*h=3 by omega] at bd
  have rel : 2*e-u+u=2*e := by omega
  nlinarith only [bd,Nat.pow_le_pow_left le 2,rel,ht,le,large,Nat.mul_le_mul_left h large]

#print axioms hibiscus_extra
#print axioms hibiscus_impossible

end FiveSeedForest
