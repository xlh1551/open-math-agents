import KnautiaShort

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem kna_large (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q)
    (K : KnautiaData e p k b c R) (lt : k<t) (kp : 1≤k) : 8*(c*p)<q := by
  let v := t-k
  have ht := H.time
  obtain ⟨oe,big,md⟩ := imp_modulus bad K.dv
  have res := imp_upper_residue H.high H.hu ht oe md (Int.ModEq.refl _)
  have hit := kna_residue K.hit res (show t=k+v by unfold v;omega)
  obtain ⟨sm,mod⟩ := kna_short (show 1≤v by unfold v;omega)
    (show 2*v+1≤2*bayWidth d-e by unfold v;omega) K.sign
  have ne : (q:ℤ)≠2^(2*bayWidth d-e)+(1-2^v*R)^2 := by
    obtain ⟨a,b⟩ := jon_square bad upper H v
    rcases K.sign with rfl|rfl
    · simpa using a
    simpa using b
  have eight := (eust_residue bad upper H (R:=(2:ℤ)^(e/2)) (Int.ModEq.refl _)).2.2.1
  have lo := jon_gap bad upper H
  have qp : 0<q := lt_of_lt_of_le (by positivity) lo
  have pos : (0:ℤ)<2^(2*bayWidth d-e)+(1-2^v*R)^2 := by positivity
  let Q := (2:ℤ)^(2*bayWidth d-e)+(1-2^v*R)^2
  have gap := imp_gap K.odd qp pos eight mod hit ne
  have cop : Nat.Coprime 8 (c*p) := (Nat.coprime_two_right.mpr K.odd).symm.pow_left 3
  have eight' : Q.toNat ≡ 1+2^(2*bayWidth d-e) [MOD 8] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.toNat_of_nonneg pos.le]
    push_cast
    exact mod
  have hm : q ≡ Q.toNat [MOD c*p] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.toNat_of_nonneg pos.le]
    exact hit
  have cmp := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨eight.trans eight'.symm,hm⟩
  have cap : Q.toNat<2*q := by
    have cs : (↑((2:ℕ)^(2*bayWidth d-e)):ℤ)=(2:ℤ)^(2*bayWidth d-e) := by norm_cast
    unfold Q
    omega
  rcases gap with a|a
  · exact a
  by_contra! no
  have le : q<Q.toNat := by unfold Q;omega
  have len := Nat.le_of_dvd (Nat.sub_pos_of_lt le) cmp.dvd'
  omega

#print axioms kna_large

end FiveSeedForest
