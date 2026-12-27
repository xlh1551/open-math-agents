import TithoniaCover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem tth_all_close (bad : PoppyBad e d) (ml : 1≤m)
    (off : SldFamily m 256 512 e (bayWidth d)) : TthClose e := by
  by_cases few : m≤31
  · exact tth_contains (tgt_all_close (U:=256) bad ml few off)
  exact Or.inr ⟨d,m,bad,by omega,off⟩

theorem tth_all_256 :
    ∃ F : Finset ℕ, F.card≤2^170 ∧ ∀ (e d m : ℕ), PoppyBad e d → 1≤m →
      SldFamily m 256 512 e (bayWidth d) → e∈F := by
  obtain ⟨F,card,ok⟩ := tth_close_256
  exact ⟨F,card,fun e _ _ bad ml off => (ok e).mpr (tth_all_close bad ml off)⟩

theorem tth_at_256 :
    ∃ F : Finset ℕ, F.card≤2^170 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r m g : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → r.Prime → 1≤m → r=m*p+g → 0<g → padicValNat 2 n=p*r →
        elmDistance (padicValNat 2 n) (2*bayWidth d)≤256 →
        (elmDistance (padicValNat 2 n) (2*bayWidth d)+(m+g-1)≤512 ∨
          (2*bayWidth d≤padicValNat 2 n ∧ m+g-1≤512)) →
        padicValNat 2 n∉F → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨F,card,h⟩ := tth_all_256
  refine ⟨F,card,?_⟩
  intro n S d p r m g D free pp rp ml gap gp fac le win clear
  by_contra! fail
  exact clear (h _ d m ⟨n,S,D,free,rfl,fail⟩ ml ⟨le,p,r,g,pp,rp,fac,gap,gp,win⟩)

#print axioms tth_all_close
#print axioms tth_all_256
#print axioms tth_at_256

end FiveSeedForest
