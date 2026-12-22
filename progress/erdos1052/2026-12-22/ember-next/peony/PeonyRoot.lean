import PeonyMultiple
import OleanderHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem peony_path (F : NettleForest)
    (path : ∀p∈F.nodes,(F.kids p).card≤1) (dm : d∈F.nodes) : d%8≠3 := by
  obtain ⟨v,x,eq,_,mem⟩ := nettle_step F path dm
  have xr : x%2=1 ∧ x%3=1 := by
    rcases mem with rfl|xm
    · decide
    exact ⟨nettle_odd F xm,F.residue x xm⟩
  have dr := F.residue d dm
  intro bad
  by_cases hi : 3≤v
  · have dv : 8∣2^v*x := dvd_mul_of_dvd_left (pow_dvd_pow 2 hi) _
    omega
  have le : v≤2 := by omega
  interval_cases v <;> norm_num at eq <;> omega

theorem peony_residue (H : PeonyLower e d a h u q)
    (od : d%2=1) (ou : u%2=1)
    (val : q=3+2^u+2^((u+3)/2) ∨ q+2^((u+3)/2)=3+2^u) : d%8=3 := by
  have first := H.first
  by_cases one : u=1
  · rw [one] at val first
    norm_num at val first
    have oq : q%8=1 := by omega
    have even := dvd_pow_self 2 (by have := H.high;have := H.ha;omega : a≠0)
    have r : (2^a-d)%4=1 ∨ (2^a-d)%4=3 := by have := H.below;omega
    have sqr : (2^a-d)^2%4=1 := by
      rw [sq,Nat.mul_mod]
      rcases r with r|r <;> rw [r]
    have mq : d*q%8=d%8 := by rw [Nat.mul_mod,oq,mul_one,Nat.mod_mod]
    omega
  have dv : 8∣2^u := pow_dvd_pow 2 (by omega : 3≤u)
  have dt : 8∣2^((u+3)/2) := pow_dvd_pow 2 (by omega : 3≤(u+3)/2)
  have oq : q%8=3 := by omega
  have dd := dvd_mul_of_dvd_left dv ((2^a-d)^2)
  have mq : d*q%8=(d%8*3)%8 := by rw [Nat.mul_mod,oq]
  omega

theorem peony_partner (H : PeonyLower e d a h u q) (ep : e.Prime)
    (odd : Odd e) (ne : ¬3∣d) (room : 4*2^u+q+4<e) :
    q=3+2^u+2^((u+3)/2) ∨ q+2^((u+3)/2)=3+2^u := by
  have ou : u%2=1 := by have := H.split;have := Nat.odd_iff.mp odd;omega
  have split : e=a+(a+u) := by have := H.split;omega
  have lt : a<a+u := by omega
  obtain ⟨f,df⟩ := H.dvd
  obtain ⟨fm,dm⟩ := sorrel_pair ep odd (df.trans (mul_comm _ _)).symm ne
  obtain ⟨q',ex,_,id⟩ := yew_identity (df.trans (mul_comm _ _)).symm split lt
  rw [Nat.add_sub_cancel_left,show elmDistance d (2^a)=2^a-d by
    unfold elmDistance;have := H.below;omega,H.first] at id
  have qq := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt H.big) id
  have rel := fm.add (dm.mul_left (2^u))
  rw [Nat.add_sub_cancel_left,←qq] at ex
  rw [ex,mul_one] at rel
  have tail := (oleander_limit ou).2
  have bp : 2≤2^u := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤u by omega)
  have y := oleander_exact ep odd split lt (x:=3+2^u) (q:=q)
    (by rw [Nat.add_sub_cancel_left];omega) (by rw [Nat.add_sub_cancel_left];omega) rel
  rwa [Nat.add_sub_cancel_left] at y

#print axioms peony_path
#print axioms peony_residue
#print axioms peony_partner

end FiveSeedForest
