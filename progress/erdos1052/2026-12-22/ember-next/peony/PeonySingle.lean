import PeonyRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem peony_single (F : NettleForest) (path : ∀p∈F.nodes,(F.kids p).card≤1)
    (dm : d∈F.nodes) (H : PeonyLower e d a h u q)
    (ep : e.Prime) (odd : Odd e) : e≤4*2^u+q+4 := by
  by_contra! room
  have ou : u%2=1 := by have := H.split;have := Nat.odd_iff.mp odd;omega
  have ne : ¬3∣d := by have := F.residue d dm;omega
  exact peony_path F path dm (peony_residue H (nettle_odd F dm) ou
    (peony_partner H ep odd ne room))

theorem peony_power (H : PeonyLower e d a h u q) (bd : 2^s≤2^k*q) :
    s+2*h<a+u+6+k := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add]
  apply (Nat.mul_le_mul_right _ bd).trans_lt
  rw [mul_assoc,pow_add,mul_comm _ (2^k)]
  exact Nat.mul_lt_mul_of_pos_left H.limit (by positivity)

theorem peony_band (H : PeonyLower e d a h u q)
    (partner : e≤4*2^u+q+4) (low : 2^u<2*q) (se : 2^s≤e) : 4*h+s≤e+15 := by
  have x := peony_power H (k:=1) low.le
  have y := peony_power H (s:=s) (k:=4) (by norm_num;omega)
  have := H.split
  omega

theorem peony_exception (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime) (dvd : F.value∣2^e+1)
    (fail : e+15<4*F.cost m+Nat.log 2 e) :
    F.leaves={m} ∧ ∃u q,PeonyLower e F.value F.width (F.cost m) u q ∧
      2*q≤2^u ∧ e≤4*2^u+q+4 := by
  have se := Nat.pow_log_le_self 2 ep.ne_zero
  have narrow : 2*F.width≤e := by
    by_contra! wide
    have := oleander_height F mm least ep dvd wide
    omega
  have single : ∀p∈F.leaves,p=m := by
    intro p pm
    by_contra ne
    have five := (peony_multiple F mm least dvd narrow pm ne).2
    have := nettle_log_multi (by omega : 13*F.cost m<3*e+40) se
    omega
  obtain ⟨u,split⟩ := Nat.exists_eq_add_of_le narrow
  obtain ⟨q,H⟩ := peony_lower F mm least dvd split
  obtain ⟨dm,path⟩ := nettle_path F mm single H.big
  have partner := peony_single F path dm H ep (oleander_odd F mm least ep dvd)
  refine ⟨?_,u,q,H,?_,partner⟩
  · ext p
    rw [mem_singleton]
    exact ⟨single p,fun eq => eq.symm ▸ nettle_least F mm least⟩
  by_contra! low
  exact fail.not_ge (peony_band H partner low se)

#print axioms peony_single
#print axioms peony_power
#print axioms peony_band
#print axioms peony_exception

end FiveSeedForest
