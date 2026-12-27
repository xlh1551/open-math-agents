import GleditsiaLink

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem glt_mod (H : EndiveRecord e d j h u g m t f x q)
    (lx : i≤x+1) (le : i≤e) :
    (((d-1)%2^i+1)*(((d-1)/2^u)%2^i)+1)%2^i=
      (((d-1)%2^i+1)*((q-1)/2^u))%2^i := by
  have big := H.main.big
  have sh : (d-1)/2^u+f ≡ (q-1)/2^u [MOD 2^i] := by
    rw [cms_shift H]
    exact Nat.add_modEq_right_iff.mpr (pow_dvd_pow 2 lx)
  have md := sh.mul_left d
  rw [mul_add,H.main.df,add_left_comm] at md
  have aux := (pow_dvd_pow 2 le).zero_modEq_nat.add_right (d*((d-1)/2^u)+1)
  rw [zero_add] at aux
  have pre := (Nat.mod_modEq (d-1) (2^i)).add_right 1
  rw [Nat.sub_add_cancel (by omega : 1≤d)] at pre
  exact ((pre.mul (Nat.mod_modEq ((d-1)/2^u) (2^i))).add_right 1).trans
    ((aux.trans md).trans (pre.symm.mul_right ((q-1)/2^u)))

theorem glt_node (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 31≤t) (le : i≤64) :
    gltNode ((q-1)/2^u) (((d-1)/2^u)%15) i ((d-1)%2^i) (((d-1)/2^u)%2^i)=true := by
  have ux := H.ux
  have off := H.offset
  have sc := H.scale
  have grade := H.grade
  have sp := H.main.split
  have lt := H.main.lt
  have ou := H.ou
  have large := H.large
  have eq : 2*m+4*bayHeight d=e+elmDistance e (2*bayWidth d)+4 := by
    unfold elmDistance
    omega
  have height := (waterlily_room bad eq).2.1
  have prod := glt_mod (i:=i) H (by omega) (by omega)
  have legal := H.band.legal
  have digit := nerine_prefix legal (u+i)
  rw [pow_add,←Nat.div_div_eq_div_mul] at digit
  have dv := lav_digit (M:=2^i) (nerine_fifteen legal) (nerine_prefix legal i)
  have base : 3 < i ∨ (d-1)%2^i=0 := by
    by_cases hi : 3 < i
    · exact Or.inl hi
    have eight := H.eight
    have div : 2^3∣d-1 := by omega
    exact Or.inr (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (by omega : i≤3)).trans div))
  simp only [gltNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨prod,base⟩,dv⟩,vsc_digit (by omega) digit⟩

#print axioms glt_mod
#print axioms glt_node

end FiveSeedForest
