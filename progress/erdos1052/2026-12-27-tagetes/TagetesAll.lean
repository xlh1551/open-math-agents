import TagetesDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem tgt_split (ml : 3≤m) (mh : m≤31) (off : SldFamily m U G e j) :
    SldMany U G e j ∨ TgtMany U G e j := by
  by_cases odd : m%2=1
  · refine Or.inl ⟨(m-3)/2,by omega,?_⟩
    rwa [show 3+2*((m-3)/2)=m by omega]
  refine Or.inr ⟨(m-4)/2,by omega,?_⟩
  rwa [show 4+2*((m-4)/2)=m by omega]

theorem tgt_all_close (bad : PoppyBad e d) (ml : 1≤m) (mh : m≤31)
    (off : SldFamily m U (2*U) e (bayWidth d)) : TgtClose U e := by
  rcases (show m=1 ∨ m=2 ∨ 3≤m by omega) with rfl|rfl|lo
  · obtain ⟨le,p,r,g,pp,rp,fac,gap,gp,win⟩ := off
    exact tgt_contains (sld_contains (rdk_contains (qsn_contains
      ⟨p,r,d,pp,rp,by omega,fac,bad,le,by omega⟩)))
  · obtain ⟨le,p,r,g,pp,rp,fac,gap,gp,win⟩ := off
    exact tgt_contains (sld_contains (rdk_contains (Or.inr
      ⟨d,bad,le,p,r,pp,rp,by omega,fac,by omega⟩)))
  rcases tgt_split lo mh off with odd|even
  · exact Or.inl (Or.inr ⟨d,bad,odd⟩)
  exact Or.inr ⟨d,bad,even⟩

theorem tgt_all_range (ml : 1≤m) (mh : m≤31) (off : SldFamily m U G e j) :
    TgtRange T U V k G K e j := by
  rcases (show m=1 ∨ m=2 ∨ 3≤m by omega) with rfl|rfl|lo
  · obtain ⟨le,p,r,g,pp,rp,fac,gap,gp,win⟩ := off
    exact tgt_extends (sld_extends (rdk_extends (qsn_extends (Or.inr (Or.inr
      ⟨le,p,r,pp,rp,by omega,fac,by omega⟩)))))
  · obtain ⟨le,p,r,g,pp,rp,fac,gap,gp,win⟩ := off
    exact tgt_extends (sld_extends (rdk_extends (Or.inr
      ⟨le,p,r,pp,rp,by omega,fac,by omega⟩)))
  rcases tgt_split lo mh off with odd|even
  · exact Or.inl (Or.inr odd)
  exact Or.inr even

theorem tgt_all_256 :
    ∃ F : Finset ℕ, F.card≤2^170 ∧ ∀ (e d m : ℕ), PoppyBad e d → 1≤m → m≤31 →
      SldFamily m 256 512 e (bayWidth d) → e∈F := by
  obtain ⟨F,card,ok⟩ := tgt_close_256
  exact ⟨F,card,fun e _ _ bad ml mh off => (ok e).mpr (tgt_all_close bad ml mh off)⟩

theorem tgt_at_256 :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r m g : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → r.Prime → 1≤m → m≤31 → r=m*p+g → 0<g → padicValNat 2 n=p*r →
        elmDistance (padicValNat 2 n) (2*bayWidth d)≤256 →
        (elmDistance (padicValNat 2 n) (2*bayWidth d)+(m+g-1)≤768 ∨
          (2*bayWidth d≤padicValNat 2 n ∧ m+g-1≤768)) →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,h⟩ := tgt_uniform 256 (by decide)
  refine ⟨E,sub,card,?_⟩
  intro n S d p r m g D free pp rp ml mh gap gp fac le win clear
  exact h n S d D free (tgt_all_range ml mh ⟨le,p,r,g,pp,rp,fac,gap,gp,win⟩) clear

#print axioms tgt_split
#print axioms tgt_all_close
#print axioms tgt_all_range
#print axioms tgt_all_256
#print axioms tgt_at_256

end FiveSeedForest
