import KigeliaMask

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem kgl_high_mask (H : EndiveRecord e d j h u g m t f x q) (lo : 23≤u)
    (eq : 1+3*2^u+120*a=2^((u+3)/2)+q) : a%1024∈kglHigh := by
  obtain ⟨z,hz,lt,md⟩ := (kgl_mask H.band.legal H.eight).2
  obtain ⟨b,v⟩ := kgl_powers lo
  have ux := H.ux
  have jp : 8192∣2^j := pow_dvd_pow 2 (show 13≤j by omega)
  have dv := dvd_mul_of_dvd_left b f
  have ex := H.main.ex
  rw [←ux] at ex
  have big := H.main.big
  have rem : 8*(15*a) ≡ 8*(15*z) [MOD 8*1024] := by
    change 8*(15*a) ≡ 8*(15*z) [MOD 8192]
    unfold Nat.ModEq at md ⊢
    omega
  have he : a%1024=z%1024 := Nat.ModEq.cancel_left_of_coprime
    (by decide : Nat.Coprime 1024 15) (Nat.ModEq.mul_left_cancel' (by decide : (8:ℕ)≠0) rem)
  rw [he,Nat.mod_eq_of_lt lt]
  exact hz

theorem kgl_upper_signed (H : EndiveRecord e d j h u g m t f x q)
    (pp : p.Prime) (op : Odd p) (fac : e=p^2) (dv : 120*e∣d-1)
    (lo : 27≤u) (gap : u+38≤m) :
    ∃ w : ℕ, 0<w ∧ 1+3*2^u+120*(p*w)=2^((u+3)/2)+q ∧ 120*(p*w)≤q-1 := by
  have K : KalmiaSide e d j h u q (2^u) := Or.inr ⟨rfl,f,x,H.ux,H.main⟩
  have large := H.large
  obtain ⟨md,eight⟩ := hlsPrior_nerine_partner K pp op fac (by omega) dv
  rw [show 1+2^u+2*2^u=1+3*2^u by omega] at md
  have cop : Nat.Coprime 8 (15*p) :=
    (Nat.coprime_two_left.mpr ((show Odd (15:ℕ) by decide).mul op)).pow_left 3
  have small : 2^((u+3)/2)+q ≡ 1+3*2^u [MOD 8] := by
    have bv : 8∣2^u := pow_dvd_pow 2 (show 3≤u by omega)
    have vv : 8∣2^((u+3)/2) := pow_dvd_pow 2 (show 3≤(u+3)/2 by omega)
    unfold Nat.ModEq at eight ⊢
    omega
  have hit := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨small,md⟩
  have vlo : 0<(2:ℕ)^u := by positivity
  have vpos : 0<(2:ℕ)^((u+3)/2) := by positivity
  have vhi : 2^((u+3)/2)≤2^u := Nat.pow_le_pow_right (by decide) (by omega)
  have low := (lantana_bound H.band).1
  have scale := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show u+2≤m-2 by omega)
  rw [pow_add] at scale
  obtain ⟨w,pos,eq⟩ := hlsPrior_jade_difference
    (show 1+3*2^u<2^((u+3)/2)+q by omega) hit.symm
  rw [show 8*(15*p)*w=120*(p*w) by ring] at eq
  exact ⟨w,pos,eq,by omega⟩

theorem kgl_upper (H : EndiveRecord e d j h u g m t f x q)
    (pp : p.Prime) (op : Odd p) (fac : e=p^2) (dv : 120*e∣d-1)
    (lo : 27≤u) (distance : 4*h+2*j+72≤2*e) (bad : e+15<4*h+Nat.log 2 e) :
    ∃ w : ℕ, 0<w ∧ (120*w)^2≤2^(u-12) ∧ (p*w)%1024∈kglHigh := by
  have sp := H.main.split
  have ux := H.ux
  have sc := H.scale
  have gr := H.grade
  have large := H.large
  have gap : u+38≤m := by omega
  obtain ⟨w,pos,eq,le⟩ := kgl_upper_signed H pp op fac dv lo gap
  refine ⟨w,pos,?_,kgl_high_mask H (by omega) eq⟩
  have hi := (lantana_bound H.band).2
  rw [Nat.sub_add_cancel (show 2≤m by omega)] at hi
  refine kgl_power (x:=m) fac (by omega) ?_ (by omega)
  rw [mul_assoc,mul_comm w]
  omega

#print axioms kgl_high_mask
#print axioms kgl_upper_signed
#print axioms kgl_upper

end FiveSeedForest
