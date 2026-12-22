import KnautiaScaled

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem kna_small (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q)
    (K : KnautiaData e p k b c R) (shift : k=t+a) : c*p<2^(2*a)*q := by
  obtain ⟨oe,_,md⟩ := imp_modulus bad K.dv
  have res := imp_upper_residue H.high H.hu H.time oe md (Int.ModEq.refl _)
  have hit := kna_scale K.hit res shift
  obtain ⟨pos,less⟩ := kna_smaller (jon_gap bad upper H) K.sign a
  have dvd := Int.modEq_iff_dvd.mp hit.symm
  have le := Int.le_of_dvd (sub_pos.mpr less) dvd
  have bd : (↑(c*p):ℤ)<2^(2*a)*q := by omega
  exact_mod_cast bd

theorem kna_alternative (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q)
    (K : KnautiaData e p k b c R) (kp : 1≤k) :
    let u := 2*bayWidth d-e
    let g := e+4-4*bayHeight d
    let s := Nat.log 2 e
    (k<t ∧ s+5+b≤u+g) ∨ (t≤k ∧ s+1+b+u≤g+4*k) := by
  intro u g s
  have sc : 2*m=u+g := (fox_band bad upper H).2
  have ht : 2*t=u+1 := H.time
  have weight := K.weight
  rcases lt_or_ge k t with lt|ge
  · have margin : 4*2^(b+4)≤(8*c)^2 := by rw [pow_add,mul_pow];omega
    have lim := imp_actual K.base margin (kna_large bad upper H K lt kp) H.top sc
    exact Or.inl ⟨lt,by unfold s;omega⟩
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le ge
  have low := kna_small bad upper H K ha
  have cmp := low.trans (Nat.mul_lt_mul_of_pos_left H.top (by positivity))
  have line : 2*c*p≤1*2^(2*a+m+1) := by
    rw [pow_succ, pow_add,one_mul,mul_assoc]
    omega
  have margin : 4*1^2*2^b≤(2*c)^2 := by rw [mul_pow];omega
  have lim := imp_jump K.base (by decide : 0<1) margin line
  exact Or.inr ⟨ge,by unfold s;omega⟩

#print axioms kna_small
#print axioms kna_alternative

end FiveSeedForest
