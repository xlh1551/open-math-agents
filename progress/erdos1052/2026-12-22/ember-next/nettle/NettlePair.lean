import NettleUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nettle_pair (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (ht : F.cost m=h) (wd : F.width=c) (val : F.value=d)
    (H : NettleUpper e d f a c h q) (pm : p∈F.leaves) (ne : p≠m) :
    ∃Z : ℤ, Int.ModEq ((2^h:ℕ):ℤ) (d:ℤ) Z ∧ Z.natAbs<q := by
  obtain ⟨me,_,mo⟩ := nettle_leaf F (nettle_least F mm least)
  obtain ⟨pe,_,po⟩ := nettle_leaf F pm
  rw [ht] at me mo
  have gt : h<F.cost p := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (by have := least p (mem_filter.mp pm).1; omega)
  have gap : h+2≤F.cost p := by obtain ⟨i,hi⟩:=mo;obtain ⟨j,hj⟩:=po;omega
  have deep : ∀x∈({p,m} : Finset ℕ),2^h∣x+1 := by
    simp only [mem_insert,mem_singleton]
    rintro x (rfl|rfl)
    · rw [pe]
      exact pow_dvd_pow _ gt.le
    rw [me]
  have sub : ({p,m} : Finset ℕ)⊆F.nodes :=
    insert_subset (mem_filter.mp pm).1 (singleton_subset_iff.mpr mm)
  have cost := nettle_split F sub
  rw [sum_pair ne,card_pair ne,ht,wd] at cost
  obtain ⟨Z,hit,cap⟩ := nettle_forest F deep (val.symm ▸ H.big)
  rw [val] at hit
  exact ⟨Z,hit,cap.trans_le (nettle_budget H.low H.hc ((Nat.le_add_right _ _).trans H.first.le)
    (by omega))⟩

theorem nettle_minimum {Z : ℤ} (H : NettleUpper e d f a c h q)
    (hit : Int.ModEq ((2^h:ℕ):ℤ) (d:ℤ) Z) (size : Z.natAbs<q) :
    2^min (c-a) h<2*q := by
  have base : (2:ℤ)^c=2^(c-a)*2^a := by rw [←pow_add,Nat.sub_add_cancel H.lt.le]
  have eq : (d:ℤ)+2^(c-a)*f=2*2^c+q := by exact_mod_cast H.ex
  rw [base] at eq
  have rel : ((2^(c-a):ℕ):ℤ)∣(q:ℤ)-d := by
    refine ⟨(f:ℤ)-2*2^a,?_⟩
    push_cast
    linarith only [eq]
  have one : ((2^min (c-a) h:ℕ):ℤ)∣((2^(c-a):ℕ):ℤ) := by
    exact_mod_cast pow_dvd_pow (2:ℕ) (min_le_left (c-a) h)
  have two : ((2^min (c-a) h:ℕ):ℤ)∣((2^h:ℕ):ℤ) := by
    exact_mod_cast pow_dvd_pow (2:ℕ) (min_le_right (c-a) h)
  have dx := dvd_sub (one.trans rel) (two.trans (Int.modEq_iff_dvd.mp hit))
  have := Int.le_of_dvd (by omega : 0< (q:ℤ)-d-(Z-d)) dx
  omega

theorem nettle_lift {Z : ℤ} (hit : Int.ModEq ((2^h:ℕ):ℤ) (d:ℤ) Z) (size : Z.natAbs<q)
    (quad : d^2+2^u ≡ d*q [MOD 2^h]) (small : 2^u<2*q) (far : 4*q^2≤2^h) :
    Z^2+((2^u : ℕ):ℤ)=Z*q := by
  have m := Int.natCast_modEq_iff.mpr quad
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_mul] at m
  have eq : Int.ModEq ((2^h:ℕ):ℤ) (Z^2+((2^u:ℕ):ℤ)) (Z*q) :=
    ((hit.pow 2).add (Int.ModEq.refl _)).symm.trans (m.trans (hit.mul_right _))
  apply (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp eq.symm) ?_))
  refine lt_of_le_of_lt (Int.natAbs_sub_le _ _) ?_
  refine lt_of_le_of_lt (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl) ?_
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast]
  nlinarith only [small,far,Nat.pow_le_pow_left size.le 2,Nat.mul_le_mul_right q size.le,
    show q≤q^2 by nlinarith]

theorem nettle_power (H : NettleUpper e d f a c h q) (bd : 2^s<2*q) :
    s+2*h<c+7 := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add]
  apply (Nat.mul_lt_mul_of_pos_right bd (show 0<2^(2*h) by positivity)).trans
  rw [mul_assoc,show c+7=c+6+1 by omega,pow_succ,mul_comm _ 2]
  exact Nat.mul_lt_mul_of_pos_left H.limit (by decide)

theorem nettle_low {Z : ℤ} (H : NettleUpper e d f a c h q)
    (hit : Int.ModEq ((2^h:ℕ):ℤ) (d:ℤ) Z) (size : Z.natAbs<q)
    (bd : 2^(c-a)<2*q) : 9*h<2*e+28 := by
  have sq : 2^h<4*q^2 := by
    by_contra! far
    have eq := nettle_lift hit size (H.main.of_dvd (pow_dvd_pow 2 H.hc)) bd far
    exact nettle_nonzero hit eq (by have := H.high;omega) H.odd H.oq H.small H.below H.main
  have mid : 5*h<2*c+14 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    calc
      2^(5*h) = 2^h*(2^(2*h))^2 := by rw [←pow_mul,←pow_add];congr 1;omega
      _ < 4*q^2*(2^(2*h))^2 := Nat.mul_lt_mul_of_pos_right sq (by positivity)
      _ = 4*(q*2^(2*h))^2 := by rw [mul_pow,mul_assoc]
      _ < 4*(2^(c+6))^2 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left H.limit (by decide)) (by decide)
      _ = 2^(2*c+14) := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add];congr 1;omega
  have := nettle_power H bd
  have := H.split
  omega

#print axioms nettle_pair
#print axioms nettle_minimum
#print axioms nettle_lift
#print axioms nettle_power
#print axioms nettle_low

end FiveSeedForest
