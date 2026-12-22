import YlangDecode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

abbrev YlangCode := (ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ × ℕ

noncomputable def ylangCodes (a b w : ℕ) : Finset YlangCode :=
  poppyBlocks quillSamples w ×ˢ poppyBlocks quillAll (min a b+1) ×ˢ
    range 2 ×ˢ range 2 ×ˢ range (2^(b-min a b+1))

def YlangFor (E D a i : ℕ) (c : YlangCode) : Prop :=
  ∃ d r q k : ℕ, YlangRow (E+D*i) d (Nat.log 2 (E+D*2^c.1.1)+c.2.2.2.1) r q k c.2.2.1 ∧
    2^c.1.1 ≤ i ∧ i < 2^(c.1.1+1) ∧
    (d-1)/2^(a+1)%2^c.1.1 = c.1.2 ∧ min a r+1 = c.2.1.1 ∧
    (d-1)%2^(min a r+1) = c.2.1.2 ∧ ylangKey r a k = c.2.2.2.2

attribute [local irreducible] quillAll quillSamples

theorem ylang_assign (step : YlangStep D a) (bad : YlangBad (E+D*i) b)
    (pos : 0 < i) (size : i < 2^w) : ∃ c ∈ ylangCodes a b w, YlangFor E D a i c := by
  obtain ⟨d,s,r,q,k,z,le,H⟩ := ylang_row bad
  let j := Nat.log 2 i
  have lo : 2^j ≤ i := Nat.pow_log_le_self 2 pos.ne'
  have hi : i < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) i
  have jw : j ≤ w := (Nat.log_lt_of_lt_pow pos.ne' size).le
  obtain ⟨_,lb,ub⟩ := ylang_scale step E lo hi
  rw [←H.scale] at lb ub
  let y := s-Nat.log 2 (E+D*2^j)
  have bit : y < 2 := by unfold y; omega
  have flag : Nat.log 2 (E+D*2^j)+y=s := Nat.add_sub_of_le lb
  have high := poppy_member quillSamples jw (quill_sample H.path j (a+1))
  have low := poppy_member quillAll (show min a r+1 ≤ min a b+1 by omega)
    (quill_all_mem H.path (min a r+1))
  refine ⟨((j,(d-1)/2^(a+1)%2^j),(min a r+1,(d-1)%2^(min a r+1)),z,y,ylangKey r a k),
    mem_product.mpr ⟨high,mem_product.mpr ⟨low,mem_product.mpr ⟨mem_range.mpr H.sign,
    mem_product.mpr ⟨mem_range.mpr bit,mem_range.mpr (ylang_key H.size le a).2⟩⟩⟩⟩,
    d,r,q,k,?_,lo,hi,rfl,rfl,rfl,rfl⟩
  dsimp only
  rwa [flag]

theorem ylang_injective {c : YlangCode} (step : YlangStep D a)
    (one : YlangFor E D a i c) (two : YlangFor E D a l c) : i=l := by
  obtain ⟨d,r,q,k,F,lo,hi,high,wid,low,key⟩ := one
  obtain ⟨x,t,p,m,G,lo',hi',high',wid',low',key'⟩ := two
  have eq := congrArg (Nat.log 2) (key.trans key'.symm)
  rw [(ylang_key F.size le_rfl a).1,(ylang_key G.size le_rfl a).1] at eq
  have rt : r=t := by omega
  subst t
  have room := (ylang_scale step E lo hi).1
  rw [←F.scale] at room
  have km := ylang_first F G (ylang_step_low step E i l) (by omega)
    (low.trans low'.symm) (key.trans key'.symm)
  subst m
  have link := ylang_second F G step room (high.trans high'.symm)
  rw [pow_succ] at hi hi'
  exact Nat.le_antisymm (link.le_of_lt_add (by omega)) (link.symm.le_of_lt_add (by omega))

#print axioms ylang_assign
#print axioms ylang_injective

end FiveSeedForest
