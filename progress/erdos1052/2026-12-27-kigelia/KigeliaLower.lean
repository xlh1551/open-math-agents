import KigeliaMask

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem kgl_cancel (md : 30*a ≡ 30*b [MOD 8192]) : a ≡ b [MOD 4096] := by
  have eq : 2*(15*a) ≡ 2*(15*b) [MOD 2*4096] := by
    rw [←mul_assoc,←mul_assoc]
    exact md
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 4096 15)
    (Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ)≠0) eq)

theorem kgl_low_mask (H : IstData e d j h u m q) (lo : 23≤u) :
    ∃ z∈kglLow, z<4096 ∧ q ≡ 3+30*z [MOD 8192] := by
  obtain ⟨z,hz,lt,md⟩ := (kgl_mask H.band.legal H.eight).1
  have eight := H.eight
  have odd : Odd d := Nat.odd_iff.mpr (by omega)
  have eq : d*q ≡ 1 [MOD 8192] := by
    rw [←H.lower.first]
    simpa only [zero_mul,zero_add] using
      (((kgl_powers lo).1.modEq_zero_nat.mul_right ((2^j-d)^2)).add_right 1)
  exact ⟨z,hz,lt,Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_right.mpr odd).pow_right 13).symm (eq.trans md.symm)⟩

theorem kgl_half (p : ℕ) (res : k%8=2 ∨ k%8=6) :
    ∃ w : ℕ, 0<w ∧ Odd w ∧ 15*p*k=30*(p*w) := by
  have eq : k=2*(k/2) := by omega
  refine ⟨k/2,by omega,Nat.odd_iff.mpr (by omega),?_⟩
  conv_lhs => rw [eq]
  ring

theorem kgl_positive (lo : 23≤u) (lt : z<4096)
    (md : q ≡ 3+30*z [MOD 8192])
    (eq : 2^u+3+30*a=2^((u+3)/2)+q) : a%4096=z := by
  obtain ⟨b,v⟩ := kgl_powers lo
  have rem : 30*a ≡ 30*z [MOD 8192] := by
    unfold Nat.ModEq at md ⊢
    omega
  exact (show a%4096=z%4096 from kgl_cancel rem).trans (Nat.mod_eq_of_lt lt)

theorem kgl_negative (lo : 23≤u) (lt : z<4096)
    (md : q ≡ 3+30*z [MOD 8192])
    (eq : 2^((u+3)/2)+q+30*a=2^u+3) : (4096-a%4096)%4096=z := by
  obtain ⟨b,v⟩ := kgl_powers lo
  have rem : 30*(a+z) ≡ 30*0 [MOD 8192] := by
    unfold Nat.ModEq at md ⊢
    omega
  have h := kgl_cancel rem
  unfold Nat.ModEq at h
  omega

theorem kgl_lower (bad : PoppyBad e d) (pp : p.Prime) (fac : e=p^2)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q) :
    ∃ w : ℕ, 0<w ∧ Odd w ∧
      (((30*w)^2≤2^(u-12) ∧ (p*w)%4096∈kglLow) ∨
       ((30*w)^2≤2^(3*u-100) ∧ (4096-(p*w)%4096)%4096∈kglLow)) := by
  obtain ⟨_,_,_,lo,cap,base,_⟩ := jtr_facts bad pp fac H
  have large := (quill_facts bad).2.2.1
  obtain ⟨z,hz,lt,md⟩ := kgl_low_mask H lo
  rcases jtr_signed bad pp fac H with ⟨k,res,eq,le⟩|⟨k,res,eq,le⟩
  · obtain ⟨w,pos,odd,scale⟩ := kgl_half (k:=k) p (by split at res <;> omega)
    rw [scale] at eq le
    refine ⟨w,pos,odd,Or.inl ⟨?_,?_⟩⟩
    · refine kgl_power (x:=m) fac (by omega) ?_ (by omega)
      rw [mul_assoc,mul_comm w]
      have := H.upper
      omega
    rw [kgl_positive lo lt md eq]
    exact hz
  obtain ⟨w,pos,odd,scale⟩ := kgl_half (k:=k) p (by split at res <;> omega)
  rw [scale] at eq le
  refine ⟨w,pos,odd,Or.inr ⟨?_,?_⟩⟩
  · refine kgl_power (x:=u) fac (by omega) ?_ (by omega)
    rw [mul_assoc,mul_comm w]
    exact le
  rw [kgl_negative lo lt md eq]
  exact hz

#print axioms kgl_cancel
#print axioms kgl_low_mask
#print axioms kgl_half
#print axioms kgl_positive
#print axioms kgl_negative
#print axioms kgl_lower

end FiveSeedForest
