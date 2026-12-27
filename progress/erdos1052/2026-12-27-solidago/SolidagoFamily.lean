import SolidagoCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def SldFamily (m U G e j : ℕ) : Prop :=
  elmDistance e (2*j)≤U ∧ ∃ p r g : ℕ, p.Prime ∧ r.Prime ∧ e=p*r ∧ r=m*p+g ∧ 0<g ∧
    (elmDistance e (2*j)+(m+g-1)≤G ∨ (2*j≤e ∧ m+g-1≤G))

theorem sld_family (bad : PoppyBad e d) (off : SldFamily m U G e (bayWidth d))
    (ml : 3≤m) (om : Odd m) (zm : Z≤m) (mz : m+1≤64*Z^2) (mb : m+1≤2^b)
    (base : 7≤A) (ka : K≤A) (ub : U≤2*K) (span : G≤A+K) :
    Nat.log 2 e≤2*A+b-1 ∨ e∈sldTail m Z A K U := by
  obtain ⟨le,p,r,g,pp,rp,fac,gap,gp,win⟩ := off
  by_cases large : 2^A≤p
  · exact Or.inr (sld_mem bad pp rp fac ml om gap gp zm mz base ka large le ub (by omega))
  exact Or.inl (sld_small_log ka pp rp fac (lt_of_not_ge large) ml mb gap (by omega))

theorem sld_fixed (m U G : ℕ) (ml : 3≤m) (om : Odd m) :
    let K := (U+1)/2
    let A := 7+K+G
    let T := 2*A+m-1
    ∃ F : Finset ℕ,
      F.card≤2^(31+(5*((T+U-12)/2)+17)/18)+5*m*m*(U+1)*(A+K+1)*2^K ∧
      ∀ e, e∈F ↔ ∃ d, PoppyBad e d ∧ SldFamily m U G e (bayWidth d) := by
  intro K A T
  refine ⟨(oncSet T U ∪ sldTail m m A K U).filter
    (fun e => ∃ d, PoppyBad e d ∧ SldFamily m U G e (bayWidth d)),?_,?_⟩
  · exact (card_filter_le _ _).trans ((card_union_le _ _).trans
      (Nat.add_le_add (onc_card T U) (sld_tail_card _ _ _ _ _)))
  intro e
  rw [mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨d,bad,off⟩ := h
  rcases sld_family (Z:=m) (A:=A) (K:=K) (b:=m) bad off ml om le_rfl (by nlinarith)
    (Nat.lt_two_pow_self) (by unfold A;omega) (by unfold A;omega)
    (by unfold K;omega) (by unfold A;omega) with small|tail
  · exact mem_union_left _ (onc_mem.mpr ⟨small,d,bad,off.1⟩)
  exact mem_union_right _ tail

#print axioms sld_family
#print axioms sld_fixed

end FiveSeedForest
