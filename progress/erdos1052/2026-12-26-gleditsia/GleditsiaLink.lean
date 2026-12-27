import GleditsiaCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem glt_link (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 31≤t) (deep : t-1+L≤m) (bot : n=jsnBottom q m (t-1+L))
    (cy : 2^12 ≡ 1 [MOD p]) :
    (((d-1)%p+1)*(((d-1)/2^u)%p)+(2^(3*(e%4)-2)+1))%p=
      (((d-1)%p+1)*(2^((2*(bayHeight d%60)+t-2)%12)+n/2^L))%p := by
  have six : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue
  have off := H.offset
  have ux := H.ux
  have gr := H.grade
  have sc := H.scale
  have sp := H.main.split
  have lt := H.main.lt
  have big := H.main.big
  have ha : (2*(bayHeight d%60)+t-2)%12=(x+1)%12 := by omega
  have hb : 3*(e%4)-2=e%12 := by omega
  have xp := wei_reduce cy ha
  have ep := wei_reduce cy hb
  have pre := (Nat.mod_modEq (d-1) p).add_right 1
  rw [Nat.sub_add_cancel (by omega : 1≤d)] at pre
  have eq : d*((d-1)/2^u)+(2^e+1)=d*(2^(x+1)+n/2^L) := by
    rw [←H.main.df,←mul_add,cms_shift H,glt_cut H tp deep bot]
  have out := (pre.mul (Nat.mod_modEq ((d-1)/2^u) p)).add (ep.symm.add_right 1)
  rw [eq] at out
  exact out.trans (pre.symm.mul (xp.add_right (n/2^L)))

theorem glt_keep (pp : p.Prime) (oddp : p≠2) (ban : ¬p∣A/2^i+1) :
    (A%p+2^i)%p ≠ A%2^i%p := by
  intro eq
  have md : A%2^i+2^i*(A/2^i+1) ≡ A%2^i+0 [MOD p] := by
    rw [Nat.mul_succ,←add_assoc,Nat.mod_add_div,add_zero]
    exact (((Nat.mod_modEq A p).add_right (2^i)).symm.trans eq)
  have dv := Nat.add_modEq_left_iff.mp md
  exact ban ((pp.dvd_mul.mp dv).resolve_left (lav_nopow pp oddp i))

theorem glt_nonzero (bad : PoppyBad e d) (pp : p.Prime) (oddp : p≠2) (small : p≤17) :
    (d-1)%p+1≠p := by
  obtain ⟨_,_,big,_⟩ := quill_facts bad
  have ban := saffron_avoid bad pp oddp (ulmus_small bad (by omega)) 0
  have hit := glt_keep pp oddp ban
  intro eq
  apply hit
  rw [pow_zero,eq,Nat.mod_self,Nat.mod_one,Nat.zero_mod]

#print axioms glt_link
#print axioms glt_keep
#print axioms glt_nonzero

end FiveSeedForest
