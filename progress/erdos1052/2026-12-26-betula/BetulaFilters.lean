import BetulaRun
import BetulaTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem btl_table (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) :
    btlTable (bayHeight d%60)=true := by
  obtain ⟨big,_,phase⟩ := nym_data bad H
  have hp : 5<bayHeight d := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h
    omega
  have prime : (bayHeight d).Prime := by
    obtain ⟨n,S,D,free,rfl,_⟩ := bad
    exact (camellia_leaf D free).2.1
  have three : ¬3∣bayHeight d := by
    intro dv
    rcases (Nat.dvd_prime prime).mp dv with a|a <;> omega
  have five : ¬5∣bayHeight d := by
    intro dv
    rcases (Nat.dvd_prime prime).mp dv with a|a <;> omega
  have table : ∀ i : Fin 60, i.val%4=1 → ¬3∣i.val → ¬5∣i.val →
      i.val=1 ∨ i.val=13 ∨ i.val=17 ∨ i.val=29 ∨ i.val=37 ∨ i.val=41 ∨ i.val=49 ∨ i.val=53 := by decide +kernel
  have h := table ⟨bayHeight d%60,by omega⟩
    (show bayHeight d%60%4=1 by omega) (show ¬3∣bayHeight d%60 by omega)
    (show ¬5∣bayHeight d%60 by omega)
  simp only at h
  rcases h with r|r|r|r|r|r|r|r <;> rw [r]
  · exact btl_row_1
  · exact btl_row_13
  · exact btl_row_17
  · exact btl_row_29
  · exact btl_row_37
  · exact btl_row_41
  · exact btl_row_49
  · exact btl_row_53

theorem btl_mod (R : BtlRun e d u g m t f x q a)
    (cycle : 2^N ≡ 1 [MOD p]) (div : p∣2717) :
    (d-1)/2^u+(2^(e%N)+1) ≡ 2^((2*bayHeight d+t-2)%N)+2^((t-3)%N) [MOD p] := by
  have H := R.main
  have ux := H.ux
  have off := H.offset
  have sc := H.scale
  have grade := H.grade
  have sp := H.main.split
  have lt := H.main.lt
  have big := H.main.big
  have xp : x+1=2*bayHeight d+t-2 := by omega
  have md := (div.trans R.primes).modEq_zero_nat.add_right 1
  rw [Nat.sub_add_cancel (by omega : 1≤d),zero_add] at md
  have fm := md.mul_right f
  rw [H.main.df,one_mul] at fm
  have fp := fm.symm.trans ((wei_reduce cycle rfl (h:=e)).add_right 1)
  have eq := cms_shift H
  rw [R.low,xp] at eq
  refine ((fp.add_left ((d-1)/2^u)).symm).trans ?_
  rw [eq]
  exact (wei_reduce cycle rfl).add (wei_reduce cycle rfl)

theorem btl_low (R : BtlRun e d u g m t f x q a)
    (eq : pavY d m k=2^j*((d-1)/2^u)+r) :
    btlLow (bayHeight d%60) (t%60) (e%60) j r=true := by
  rw [btlLow,List.all_eq_true]
  intro p hp
  have spec : p.Prime ∧ p≠2 ∧ p≤13 ∧ 2^60 ≡ 1 [MOD p] ∧ p∣2717 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> decide
  obtain ⟨pr,oddp,size,cycle,div⟩ := spec
  have tp := R.tp
  have large := R.main.large
  have md := btl_mod R cycle div
  rw [show (2*bayHeight d+t-2)%60=(2*(bayHeight d%60)+t%60+58)%60 by omega,
    show (t-3)%60=(t%60+57)%60 by omega] at md
  rw [bne_iff_ne]
  intro hit
  have out := (((md.mul_left (2^j)).add_right r).add_right 1).trans hit
  rw [mul_add,show ∀ x y z : ℕ, x+y+z+1=x+z+1+y by intros;omega,←eq] at out
  have dv : p∣pavY d m k+1 := Nat.add_modEq_right_iff.mp out
  exact saffron_avoid R.bad pr oddp (ulmus_small R.bad (by omega)) _ dv

theorem btl_high (R : BtlRun e d u g m t f x q a) (ip : i≤32) :
    nymHigh (bayHeight d%60) (t%60+(a-t)+i)
      (2^(t%60+(a-t)+i)+rdoU d a i)=true := by
  have rm := R.room
  have lb := R.lb
  have tp := R.tp
  have test := nym_high R.bad R.main rfl (by omega : a+i≤m)
  rw [(btl_top R ip).1,nymHigh,List.all_eq_true] at test
  rw [nymHigh,List.all_eq_true]
  intro p hp
  have cycle : 2^60 ≡ 1 [MOD p] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  have md := (nym_reduce cycle (rfl : t%60=t%60)).mul_right (2^(a-t+i))
  rw [←pow_add,←pow_add,show t+(a-t+i)=a+i by omega,←add_assoc] at md
  have top := md.mul_left (2^(bayHeight d%60))
  rw [←pow_add,←pow_add] at top
  specialize test p hp
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne] at test ⊢
  exact fun hit => test (((md.add_right _).trans hit).trans top.symm)

#print axioms btl_table
#print axioms btl_mod
#print axioms btl_low
#print axioms btl_high

end FiveSeedForest
