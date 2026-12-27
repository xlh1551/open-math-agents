import ProteaBudget

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

def PrtRange (T U V k G e j : ℕ) : Prop :=
  (Nat.log 2 e≤T ∧ elmDistance e (2*j)≤U) ∨
  (e.Prime ∧ e-2*j≤max V (Nat.log 2 e+k)) ∨
  (elmDistance e (2*j)≤U ∧ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p≤r ∧ e=p*r ∧
    (elmDistance e (2*j)+(r-p)≤G ∨ (2*j≤e ∧ r-p≤G)))

theorem prt_extends (step : 2*U≤G) (old : OncRange T U V k e j) :
    PrtRange T U V k G e j := by
  rcases old with b|p|⟨le,p,r,pp,rp,near,fac,gap⟩
  · exact Or.inl b
  · exact Or.inr (Or.inl p)
  exact Or.inr (Or.inr ⟨le,p,r,pp,rp,near,fac,Or.inl (by omega)⟩)

theorem prt_height {S W : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pos : 1≤R) (size : 4*U≤T) (wide : 2*R≤V)
    (budget : 3*K+4≤2*A) (ub : U≤2*K) (gmax : G≤A+K) (cap : 2*A≤T)
    (sq : ∀ p : ℕ, p.Prime → padicValNat 2 n=p^2 →
      elmDistance (padicValNat 2 n) (2*bayWidth d)≤U → p%2^R∉W →
      4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15)
    (win : PrtRange T U V k G (padicValNat 2 n) (bayWidth d))
    (clear : padicValNat 2 n%2^R∉prtJoint R T U V k W A K) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have avoid : padicValNat 2 n%2^R∉oncJoint R T U V k W :=
    fun h => clear (mem_union_left _ h)
  have block (old : OncRange T U V k (padicValNat 2 n) (bayWidth d)) : False :=
    bad.not_ge (onc_height D free pos size wide sq old avoid)
  rcases win with b|pr|⟨le,p,r,pp,rp,near,fac,gap⟩
  · exact block (Or.inl b)
  · exact block (Or.inr (Or.inl pr))
  rcases near.eq_or_lt with same|lt
  · exact block (Or.inr (Or.inr ⟨le,p,r,pp,rp,near,fac,by omega⟩))
  by_cases large : 2^A≤p
  · apply clear
    apply mem_union_right
    exact mem_image_of_mem _ (prt_mem fail pp rp fac lt budget large le ub (by omega))
  have h := prt_small_log budget pp rp fac (lt_of_not_ge large) (by omega)
  exact block (Or.inl ⟨h.trans cap,le⟩)

#print axioms prt_extends
#print axioms prt_height

end FiveSeedForest
