import LeucadendronWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem mnd_head (H : EndiveRecord e d j h u g m t f x q) (small : t≤9) :
    jsnTop d j h 8=256 := by
  have hv := (lcd_table H small).1
  have sz := (lcd_size H).1
  have deep := H.deep
  let p := jsnTop d j h 8
  have lo : 256≤p := (endive_high H.band (by have := H.main.hc;omega : j=j-h+h)
    H.odd (by omega) (rfl : p=(2^j-d)/2^(j-h-8))).1
  have bd := (jsn_band H.band (by decide : 2≤8) (by omega) deep (by omega)
    (rfl : p=(2^j-d)/2^(j-h-8)) hv.symm).1
  have lim : p<258 := by
    by_contra! no
    exact (by decide : ¬(258:ℕ)^2<2^(8+2)*(64+1)) ((Nat.pow_le_pow_left no 2).trans_lt bd)
  have ne : p≠257 := by
    intro eq
    have hi := jsn_high H.band (by have := H.main.hc;omega : j=j-h+h)
      H.odd (by omega : 8≤j-h) (rfl : p=(2^j-d)/2^(j-h-8))
    rw [eq] at hi
    revert hi
    decide
  change p=256
  omega

theorem mnd_phase (hi : endiveDigit (endiveDiff (2^(a+1+1)) (2^(a+1)+1+1))=true) :
    4∣a := by
  have hm : (2^(a+1)+1+1)%15=(2^((a+1)%4)+1+1)%15 := by
    have aux : 2^(a+1) ≡ 2^((a+1)%4) [MOD 15] := nerine_cycle _
    exact (aux.add_right 1).add_right 1
  unfold endiveDiff at hi
  rw [nerine_cycle,hm] at hi
  by_contra no
  rcases (show a%4=1 ∨ a%4=2 ∨ a%4=3 by omega) with h|h|h
  · rw [show (a+1+1)%4=3 by omega,show (a+1)%4=2 by omega] at hi
    revert hi
    decide
  · rw [show (a+1+1)%4=0 by omega,show (a+1)%4=3 by omega] at hi
    revert hi
    decide
  rw [show (a+1+1)%4=1 by omega,show (a+1)%4=0 by omega] at hi
  revert hi
  decide

theorem mnd_run (H : EndiveRecord e d j h u g m t f x q) (small : t≤9) :
    ∃ a, 8≤a ∧ a+1≤j-h ∧ 4∣a ∧ jsnTop d j h a=2^a ∧
      jsnTop d j h (a+1)=2^(a+1)+1 := by
  have sz := (lcd_size H).1
  have head := mnd_head H small
  have bd := H.band.low
  have strict : 2^(j-h)<2^j-d := by
    have ev := dvd_pow_self 2 (by omega : j-h≠0)
    have ep := dvd_pow_self 2 (by omega : j≠0)
    have od := H.main.odd
    have below := H.main.below
    omega
  have ex : ∃ k, 8≤k ∧ k≤j-h ∧ 2^k<jsnTop d j h k := by
    refine ⟨j-h,by omega,le_rfl,?_⟩
    simpa only [jsnTop,Nat.sub_self,pow_zero,Nat.div_one] using strict
  let a := Nat.find ex - 1
  obtain ⟨first,last,more⟩ := Nat.find_spec ex
  have start : 8<Nat.find ex := by
    by_contra! no
    rw [show Nat.find ex=8 by omega,head] at more
    exact (by decide : ¬(2:ℕ)^8<256) more
  have step : Nat.find ex=a+1 := by unfold a;omega
  rw [step] at last more
  have ap : 8≤a := by omega
  have pre : jsnTop d j h a≤2^a := by
    by_contra! no
    exact Nat.find_min ex (show a<Nat.find ex by omega) ⟨ap,by omega,no⟩
  have nxt : ∃ i∈[0,1],jsnTop d j h (a+1)=2*jsnTop d j h a+i := jsn_child last
  obtain ⟨i,ii,eq⟩ := nxt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ii
  rw [pow_succ'] at more
  have pe : jsnTop d j h a=2^a := by omega
  have ne : jsnTop d j h (a+1)=2^(a+1)+1 := by rw [pow_succ'];omega
  have hi := jsn_high H.band (by have := H.main.hc;omega : j=j-h+h)
    H.odd last (rfl : jsnTop d j h (a+1)=(2^j-d)/2^(j-h-(a+1)))
  rw [ne] at hi
  exact ⟨a,ap,last,mnd_phase hi,pe,ne⟩

theorem mnd_low (H : EndiveRecord e d j h u g m t f x q) (small : t≤9) :
    (q-1)/2^u=2^(t-3) ∧ (d-1)/2^u%15=0 := by
  obtain ⟨quot,cases⟩ := lcd_table H small
  have off := H.offset
  have deep := H.deep
  have sc := H.scale
  have grade := H.grade
  have odd := H.odd
  have sp := H.main.split
  have lt := H.main.lt
  have ux := H.ux
  have eq : 64/2^(9-t)=(q-1)/2^u := by
    rw [←quot,Nat.div_div_eq_div_mul,←pow_add,show m-8+(9-t)=u by omega]
  have ym := endive_y H.main H.band.legal ux (rfl : e%4=e%4)
    (by omega : (x+1)%4=t%4) off deep quot.symm (by omega : 0+t≤9)
  rw [Nat.sub_zero] at ym
  rw [←eq,←ym]
  rcases cases with ⟨hw,ht⟩|⟨hw,ht|ht⟩ <;> rw [hw,ht] <;> decide

#print axioms mnd_head
#print axioms mnd_phase
#print axioms mnd_run
#print axioms mnd_low

end FiveSeedForest
