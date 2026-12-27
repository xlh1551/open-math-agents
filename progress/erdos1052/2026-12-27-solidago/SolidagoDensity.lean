import SolidagoJoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

noncomputable def sldStandard (R : ℕ) :=
  sldJoint R (23*R/5) R (14*R/5) (R/2) (mhnStandard R) (23*R/10) ((7*R+9)/10)

noncomputable def sldWide (R : ℕ) :=
  sldJoint R (141*R/25) (7*R/5) (88*R/25) (7*R/10) (mhnWide R) (141*R/50) ((9*R+9)/10)

theorem sld_standard_card (lo : 4≤R) :
    (sldStandard R).card≤2^(31+(7*R+8)/9) := by
  unfold sldStandard
  apply sld_joint_card _ (ndn_standard_card lo) (mhn_standard_card (by omega : 1≤R))
  all_goals omega

theorem sld_wide_card (lo : 4≤R) :
    (sldWide R).card≤2^(31+(44*R+44)/45) := by
  unfold sldWide
  apply sld_joint_card _ (ndn_wide_card lo) (mhn_wide_card (by omega : 1≤R))
  all_goals omega

theorem sld_standard_rate (large : 9*(b+32)≤2*R) :
    2^b*(sldStandard R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (sld_standard_card (by omega : 4≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sld_wide_rate (large : 45*(b+32)≤R) :
    2^b*(sldWide R).card≤2^(R-1) := by
  apply (Nat.mul_le_mul_left (2^b) (sld_wide_card (by omega : 4≤R))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sld_uniform (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(31+(7*R+8)/9) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        SldRange (23*R/5) R (14*R/5) (R/2) (3*R) ((7*R+9)/10) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨sldStandard R,sld_subset _ _ _ _ _ _ _ _,sld_standard_card lo,?_⟩
  intro n S d D free win clear
  refine sld_height (R:=R) (W:=mhnStandard R) (A:=(23*R/10)) (K:=((7*R+9)/10)) D free
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ win clear
  intro p pp fac le hp
  exact mhn_standard_height D free pp fac (by omega) le hp

theorem sld_uniform_wide (R : ℕ) (lo : 4≤R) :
    ∃ E : Finset ℕ, E ⊆ range (2^R) ∧ E.card≤2^(31+(44*R+44)/45) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        SldRange (141*R/25) (7*R/5) (88*R/25) (7*R/10) (93*R/25) ((9*R+9)/10) (padicValNat 2 n) (bayWidth d) →
        padicValNat 2 n%2^R∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨sldWide R,sld_subset _ _ _ _ _ _ _ _,sld_wide_card lo,?_⟩
  intro n S d D free win clear
  refine sld_height (R:=R) (W:=mhnWide R) (A:=(141*R/50)) (K:=((9*R+9)/10)) D free
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ win clear
  intro p pp fac le hp
  exact mhn_wide_height (R:=R) D free pp fac (by omega) (by omega) hp

theorem sld_in_many (pp : p.Prime) (rp : r.Prime) (fac : e=p*r)
    (ml : 3≤m) (mh : m≤31) (om : Odd m) (gap : r=m*p+g) (gp : 0<g)
    (le : elmDistance e (2*j)≤U)
    (win : elmDistance e (2*j)+(m+g-1)≤G ∨ (2*j≤e ∧ m+g-1≤G)) :
    SldMany U G e j := by
  have := Nat.odd_iff.mp om
  refine ⟨(m-3)/2,by omega,?_⟩
  rw [show 3+2*((m-3)/2)=m by omega]
  exact ⟨le,p,r,g,pp,rp,fac,gap,gp,win⟩

theorem sld_full_close_256 (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (ml : 3≤m) (mh : m≤31) (om : Odd m)
    (gap : r=m*p+g) (gp : 0<g) (le : elmDistance e (2*bayWidth d)≤256)
    (win : m+g-1≤256 ∨ (2*bayWidth d≤e ∧ m+g-1≤512)) : SldClose 256 e :=
  Or.inr ⟨d,bad,sld_in_many pp rp fac ml mh om gap gp le (by omega)⟩

theorem sld_at_256 :
    ∃ E : Finset ℕ, E ⊆ range (2^256) ∧ E.card≤2^231 ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p r m g : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → r.Prime → 3≤m → m≤31 → Odd m → r=m*p+g → 0<g → padicValNat 2 n=p*r →
        elmDistance (padicValNat 2 n) (2*bayWidth d)≤256 →
        (elmDistance (padicValNat 2 n) (2*bayWidth d)+(m+g-1)≤768 ∨
          (2*bayWidth d≤padicValNat 2 n ∧ m+g-1≤768)) →
        padicValNat 2 n%2^256∉E → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  obtain ⟨E,sub,card,h⟩ := sld_uniform 256 (by decide)
  refine ⟨E,sub,card,?_⟩
  intro n S d p r m g D free pp rp ml mh om gap gp fac le win clear
  exact h n S d D free (Or.inr (sld_in_many pp rp fac ml mh om gap gp le win)) clear

#print axioms sld_standard_card
#print axioms sld_wide_card
#print axioms sld_standard_rate
#print axioms sld_wide_rate
#print axioms sld_uniform
#print axioms sld_uniform_wide
#print axioms sld_in_many
#print axioms sld_full_close_256
#print axioms sld_at_256

end FiveSeedForest
