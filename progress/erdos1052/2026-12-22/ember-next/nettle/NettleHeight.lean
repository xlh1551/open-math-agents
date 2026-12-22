import NettlePath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nettle_index (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (dvd : F.value∣2^e+1) (proper : F.value<2^e+1) (wide : e<2*F.width) :
    ∃f a q,NettleUpper e F.value f a F.width (F.cost m) q := by
  obtain ⟨f,df⟩ := dvd
  have other : 1<f := by
    by_contra! small
    have := Nat.mul_le_mul_left F.value small
    rw [mul_one] at this
    omega
  obtain ⟨_,_,_,_,near⟩ := nettle_interval F mm least rfl rfl rfl
  have le : F.width≤e := by
    by_contra! low
    have cmp : 2^(e+1)≤2^F.width := Nat.pow_le_pow_right (by decide) low
    rw [pow_succ] at cmp
    omega
  obtain ⟨q,upper⟩ := nettle_upper F mm least rfl rfl rfl df.symm other
    (show e=e-F.width+F.width by omega) (by omega)
  exact ⟨_,_,q,upper⟩

theorem nettle_log (s : ℕ) : 13*s≤2^s+36 := by
  by_cases low : s<4
  · interval_cases s <;> decide
  have h : 4≤s := by omega
  induction s, h using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have := Nat.pow_le_pow_right (by decide : 0<2) hs
    rw [pow_succ]
    omega

theorem nettle_log_multi (bd : 13*h<3*e+40) (se : 2^s≤e) : 4*h+s≤e+14 := by
  have := nettle_log s
  omega

theorem nettle_log_single (H : NettleUpper e d f a c h q)
    (bd : 2^(c-a)<2*q) (lin : e≤8*q) (se : 2^s≤e) : 4*h+s≤e+14 := by
  have step : s+2*h<c+9 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    calc
      2^(s+2*h)=2^s*2^(2*h) := pow_add _ _ _
      _ ≤ (8*q)*2^(2*h) := Nat.mul_le_mul_right _ (se.trans lin)
      _ = 8*(q*2^(2*h)) := mul_assoc _ _ _
      _ < 8*2^(c+6) := Nat.mul_lt_mul_of_pos_left H.limit (by decide)
      _ = 2^(c+9) := by rw [show (8:ℕ)=2^3 by decide,←pow_add];congr 1;omega
  have := H.split
  have := nettle_power H bd
  omega

theorem nettle_multiple_height (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (dvd : F.value∣2^e+1) (proper : F.value<2^e+1)
    (wide : e<2*F.width) (pm : p∈F.leaves) (ne : p≠m) :
    13*F.cost m<3*e+40 := by
  obtain ⟨f,a,q,H⟩ := nettle_index F mm least dvd proper wide
  exact nettle_multi F mm least rfl rfl rfl H pm ne

#print axioms nettle_index
#print axioms nettle_log
#print axioms nettle_log_multi
#print axioms nettle_log_single
#print axioms nettle_multiple_height

end FiveSeedForest
