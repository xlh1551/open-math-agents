import TracheliumJoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll tclZeros tclAll

theorem tcl_family (bad : PoppyBad e d) (ml : 3≤m) (off : SldFamily m U G e (bayWidth d))
    (h : TClBudget R T U G X Y f) (width : U≤2*R) :
    Nat.log 2 e≤T ∨ e%2^R∈tclZeros R U (X+Y) ∨ e∈tclAll X Y U := by
  obtain ⟨t,start,ra,ka,uk,ng,nb,lim,num,_⟩ := h
  obtain ⟨le,p,r,g,pp,rp,fac,gap,gp,win⟩ := off
  by_cases large : 2^X≤p
  · exact Or.inr (tcl_mem bad pp rp fac ml gap gp (by omega) ra ka nb width uk large le (by omega))
  have mb : m+1≤2^(11+2*t) := (show m+1≤X+Y+1 by omega).trans (tcl_base num)
  exact Or.inl ((sld_small_log ka pp rp fac (lt_of_not_ge large) ml mb gap (by omega)).trans lim)

theorem tcl_height {S W : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (h : TClBudget R T U G X Y f) (width : U≤2*R) (pos : 1≤R) (size : 4*U≤T) (wide : 2*R≤V)
    (budget : 3*K+4≤2*A) (ub : U≤2*K) (gmax : G≤A+K) (cap : 2*A≤T)
    (base : 8≤A)
    (sq : ∀ p : ℕ, p.Prime → padicValNat 2 n=p^2 →
      elmDistance (padicValNat 2 n) (2*bayWidth d)≤U → p%2^R∉W →
      4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15)
    (win : TclRange T U V k G K (padicValNat 2 n) (bayWidth d))
    (clear : padicValNat 2 n%2^R∉tclJoint R T U V k W A K X Y) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have avoid : padicValNat 2 n%2^R∉rdkJoint R T U V k W A K :=
    fun hit => clear (mem_union_left _ (mem_union_left _ hit))
  have block (old : RdkRange T U V k G K (padicValNat 2 n) (bayWidth d)) : False :=
    bad.not_ge (rdk_height D free pos size wide budget ub gmax cap base sq old avoid)
  rcases win with old|⟨m,ml,off⟩
  · exact block old
  rcases tcl_family fail ml off h width with small|zero|tail
  · exact block (Or.inl (Or.inl (Or.inl ⟨small,off.1⟩)))
  · exact clear (mem_union_left _ (mem_union_right _ zero))
  exact clear (mem_union_right _ (mem_image_of_mem _ tail))

#print axioms tcl_family
#print axioms tcl_height

end FiveSeedForest
