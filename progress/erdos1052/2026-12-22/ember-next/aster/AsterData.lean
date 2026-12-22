import AsterScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def AsterAt (e g : ℕ) : Prop :=
  ∃ d, PoppyBad e d ∧ g=e+4-4*bayHeight d

theorem aster_gap (hit : AsterAt e g) :
    3≤g ∧ Odd g ∧ e%6=1 ∧ e%16=g%16 ∧ g+12≤Nat.log 2 e ∧
    ∃ h, h.Prime ∧ 4*h+g=e+4 := by
  obtain ⟨d,bad,rfl⟩ := hit
  have res := zamia_residue bad
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have phase := jasmine_height D free fail
  have low := (zephyr_witness_gap (zephyr_data D free)).1
  have odd := (zephyr_witness_gap (zephyr_data D free)).2
  exact ⟨low,odd,res,by omega,by omega,bayHeight d,(camellia_leaf D free).2.1,by omega⟩

theorem aster_large (hit : AsterAt e g) (big : 225≤X)
    (high : 252≤t) (lo : 9*X^4*t≤e) : 4*X+g<e := by
  have gap := (aster_gap hit).2.2.2.2.1
  obtain ⟨d,bad,_⟩ := hit
  have hd := (quill_facts bad).2.2.1
  have le := (nerine_growth (e:=e) (by omega)).2
  have := Nat.le_self_pow (by decide : 4≠0) X
  have := Nat.le_mul_of_pos_right (9*X^4) (by omega : 0<t)
  omega

theorem aster_step (one : AsterAt e g) (two : AsterAt f g) (le : f≤e) :
    e=f+48*((e-f)/48) := by
  obtain ⟨_,_,a,b,_⟩ := aster_gap one
  obtain ⟨_,_,c,d,_⟩ := aster_gap two
  omega

#print axioms aster_gap
#print axioms aster_large
#print axioms aster_step

end FiveSeedForest
