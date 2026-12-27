import IsatisWide

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem jtr_facts (bad : PoppyBad e d) (pp : p.Prime) (fac : e=p^2)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q) :
    Odd p ∧ e%8=1 ∧ (e%5=1 ∨ e%5=4) ∧ 23≤u ∧ 2*m+12≤Nat.log 2 e+u ∧
      100≤Nat.log 2 e+u ∧ 120*e∣d-1 := by
  have deep := ist_gap bad H
  have sc := H.scale
  have sp := H.lower.split
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨large,_,_,_,low,cap,_⟩ := (gardenia_data D free).resolve_left fail.not_ge
  have odd := pp.odd_of_ne_two (by intro eq;rw [eq] at fac;omega)
  have near := ist_square_failure D free pp fac fail
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  refine ⟨odd,by rw [fac];exact hlsPrior_nerine_eight odd,?_,by omega,by omega,by omega,dv⟩
  have p5 : ¬5∣p := by
    intro h
    rcases (Nat.dvd_prime pp).mp h with a|a
    · omega
    rw [←a] at fac
    omega
  have alts : p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
  rw [fac,Nat.pow_mod]
  rcases alts with a|a|a|a <;> rw [a] <;> decide

theorem jtr_multiplier (odd : Odd p) :
    (15*p*k%8=6 → k%8=if p%4=3 then 6 else 2) ∧
    (15*p*k%8=2 → k%8=if p%4=3 then 2 else 6) := by
  have tab : ∀ a b : Fin 8, a.val%2=1 →
      (15*a.val%8*b.val%8=6 → b.val=if a.val%4=3 then 6 else 2) ∧
      (15*a.val%8*b.val%8=2 → b.val=if a.val%4=3 then 2 else 6) := by decide +kernel
  have := Nat.odd_iff.mp odd
  have hit := tab ⟨p%8,by omega⟩ ⟨k%8,by omega⟩ (by dsimp;omega)
  change (15*(p%8)%8*(k%8)%8=6 → k%8=if p%8%4=3 then 6 else 2) ∧
    (15*(p%8)%8*(k%8)%8=2 → k%8=if p%8%4=3 then 2 else 6) at hit
  rw [show p%8%4=p%4 by omega] at hit
  rw [Nat.mul_mod (15*p) k,Nat.mul_mod 15 p]
  rw [show 15*(p%8)%8=15%8*(p%8)%8 by rw [Nat.mul_mod 15 (p%8),Nat.mod_mod]] at hit
  exact hit

theorem jtr_signed (bad : PoppyBad e d) (pp : p.Prime) (fac : e=p^2)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q) :
    (∃ k, k%8=(if p%4=3 then 6 else 2) ∧
      2^u+3+15*p*k=2^((u+3)/2)+q ∧ 15*p*k≤q-1) ∨
    (∃ k, k%8=(if p%4=3 then 2 else 6) ∧
      2^((u+3)/2)+q+15*p*k=2^u+3 ∧ 15*p*k≤2^u) := by
  obtain ⟨op,_,_,lo,_,_,dv⟩ := jtr_facts bad pp fac H
  have large := (quill_facts bad).2.2.1
  obtain ⟨md,eight⟩ := hlsPrior_nerine_partner (C:=1) (Or.inl ⟨rfl,H.lower⟩)
    pp op fac (by omega) dv
  have bv : 8∣2^u := pow_dvd_pow 2 (show 3≤u by omega)
  have vv : 8∣2^((u+3)/2) := pow_dvd_pow 2 (show 3≤(u+3)/2 by omega)
  have vlow : 4≤2^((u+3)/2) := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤(u+3)/2 by omega)
  have vhi : 2^((u+3)/2)≤2^u := Nat.pow_le_pow_right (by decide) (by omega)
  unfold Nat.ModEq at eight
  rw [show 1+2^u+2*1=2^u+3 by omega] at md
  rcases lt_or_gt_of_ne (show 2^u+3≠2^((u+3)/2)+q by omega) with pos|neg
  · obtain ⟨k,_,eq⟩ := hlsPrior_jade_difference pos md.symm
    exact Or.inl ⟨k,(jtr_multiplier (k:=k) op).1 (by omega),eq,by omega⟩
  obtain ⟨k,_,eq⟩ := hlsPrior_jade_difference neg md
  exact Or.inr ⟨k,(jtr_multiplier (k:=k) op).2 (by omega),eq,by omega⟩

theorem jtr_three (bad : PoppyBad e d) (pp : p.Prime) (fac : e=p^2)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q) (res : p%4=3) :
    (Nat.log 2 e+10≤2*u ∧ 37≤u) ∨
    (Nat.log 2 e+13≤2*m ∧ 90*p≤q-1 ∧
      (2*m≤Nat.log 2 e+15 → 2^u+3+90*p=2^((u+3)/2)+q)) := by
  obtain ⟨_,_,_,_,_,base,_⟩ := jtr_facts bad pp fac H
  have odd := H.odd
  have large := (quill_facts bad).2.2.1
  have upper := H.upper
  rcases jtr_signed bad pp fac H with ⟨k,r,eq,le⟩|⟨k,r,_,le⟩
  · rw [if_pos res] at r
    have := Nat.mul_le_mul_left (15*p) (show 6≤k by omega)
    right
    refine ⟨hlsPrior_nerine_power (t:=90) (b:=12) fac (by omega) (by omega) (by decide),
      by omega,?_⟩
    intro lim
    have small : k=6 := by
      by_contra ne
      have := Nat.mul_le_mul_left (15*p) (show 14≤k by omega)
      have := hlsPrior_nerine_power (x:=m) (t:=210) (b:=15) fac (by omega) (by omega) (by decide)
      omega
    rw [small] at eq
    omega
  rw [if_pos res] at r
  have := Nat.mul_le_mul_left (15*p) (show 2≤k by omega)
  have := hlsPrior_nerine_power (x:=u) (t:=30) (b:=9) fac (by omega) (by omega) (by decide)
  left
  omega

theorem jtr_one (bad : PoppyBad e d) (pp : p.Prime) (fac : e=p^2)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q) (res : p%4=1) :
    (Nat.log 2 e+13≤2*u ∧ 39≤u) ∨
    (Nat.log 2 e+10≤2*m ∧ 30*p≤q-1 ∧
      (2*m≤Nat.log 2 e+14 → 2^u+3+30*p=2^((u+3)/2)+q)) := by
  obtain ⟨_,_,_,_,_,base,_⟩ := jtr_facts bad pp fac H
  have odd := H.odd
  have large := (quill_facts bad).2.2.1
  have upper := H.upper
  have ne : p%4≠3 := by omega
  rcases jtr_signed bad pp fac H with ⟨k,r,eq,le⟩|⟨k,r,_,le⟩
  · rw [if_neg ne] at r
    have := Nat.mul_le_mul_left (15*p) (show 2≤k by omega)
    right
    refine ⟨hlsPrior_nerine_power (t:=30) (b:=9) fac (by omega) (by omega) (by decide),
      by omega,?_⟩
    intro lim
    have small : k=2 := by
      by_contra other
      have := Nat.mul_le_mul_left (15*p) (show 10≤k by omega)
      have := hlsPrior_nerine_power (x:=m) (t:=150) (b:=14) fac (by omega) (by omega) (by decide)
      omega
    rw [small] at eq
    omega
  rw [if_neg ne] at r
  have := Nat.mul_le_mul_left (15*p) (show 6≤k by omega)
  have := hlsPrior_nerine_power (x:=u) (t:=90) (b:=12) fac (by omega) (by omega) (by decide)
  left
  omega

#print axioms jtr_facts
#print axioms jtr_multiplier
#print axioms jtr_signed
#print axioms jtr_three
#print axioms jtr_one

end FiveSeedForest
