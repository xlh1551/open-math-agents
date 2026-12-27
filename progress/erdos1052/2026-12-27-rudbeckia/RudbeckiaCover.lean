import RudbeckiaCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M P N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def RdkBelow (U K e j : ℕ) : Prop :=
  elmDistance e (2*j)≤U ∧ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p<r ∧ r<2*p ∧ e=p*r ∧
    elmDistance e (2*j)+2*(2*p-r)≤2*K+1

def RdkClose (U e : ℕ) : Prop :=
  QsnClose U e ∨ ∃ d, PoppyBad e d ∧ RdkBelow U ((25*U+45)/46) e (bayWidth d)

theorem rdk_contains (h : QsnClose U e) : RdkClose U e := Or.inl h

theorem rdk_below (bad : PoppyBad e d) (off : RdkBelow U K e (bayWidth d))
    (base : 7≤A) (ka : K≤A) :
    Nat.log 2 e≤2*A ∨ e∈rdkTail A K U := by
  obtain ⟨le,p,r,pp,rp,lt,near,fac,win⟩ := off
  by_cases large : 2^A≤p
  · exact Or.inr (rdk_mem bad pp rp fac lt near base ka large le win)
  exact Or.inl (rdk_small_log pp rp fac (lt_of_not_ge large) near)

theorem rdk_cover (hit : RdkClose U e) (base : 7≤A) (budget : 3*K+4≤2*A)
    (ub : U≤2*K) (eq : A+K=2*U) (kdef : K=(25*U+45)/46) :
    e∈(oncSet (2*A+1) U ∪ (prtTail A K U ∪ qsnTail A K U)) ∪ rdkTail A K U := by
  rcases hit with old|⟨d,bad,off⟩
  · exact mem_union_left _ (qsn_cover old base budget ub eq)
  rw [←kdef] at off
  rcases rdk_below bad off base (by omega) with small|tail
  · exact mem_union_left _ (mem_union_left _ (onc_mem.mpr ⟨by omega,d,bad,off.1⟩))
  exact mem_union_right _ tail

theorem rdk_close_sharp (U : ℕ) (lo : 8≤U) :
    let K := (25*U+45)/46
    ∃ F : Finset ℕ, F.card≤(2^31+320*(U+1)*(2*U+1)+224*(U+1)*(K+1))*2^K ∧
      ∀ e, e∈F ↔ RdkClose U e := by
  intro K
  let A := 2*U-K
  have base : 7≤A := by unfold A K;omega
  have budget : 3*K+4≤2*A := by unfold A K;omega
  have ub : U≤2*K := by unfold K;omega
  have eq : A+K=2*U := by unfold A K;omega
  have cap : (5*((2*A+1+U-12)/2)+17)/18≤K := by unfold A K;omega
  refine ⟨((oncSet (2*A+1) U ∪ (prtTail A K U ∪ qsnTail A K U)) ∪
    rdkTail A K U).filter (RdkClose U),?_,?_⟩
  · apply (card_filter_le _ _).trans
    apply (card_union_le _ _).trans
    rw [add_mul]
    apply Nat.add_le_add _ (rdk_tail_card A K U)
    apply (card_union_le _ _).trans
    rw [add_mul]
    apply Nat.add_le_add
    · rw [←pow_add]
      exact (onc_card _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left cap 31))
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (prt_tail_card A K U) (qsn_tail_card A K U)).trans
    rw [eq]
    exact le_of_eq (by ring)
  intro e
  rw [mem_filter]
  exact ⟨And.right,fun hit => ⟨rdk_cover hit base budget ub eq rfl,hit⟩⟩

theorem rdk_close (U : ℕ) (lo : 8≤U) :
    ∃ F : Finset ℕ, F.card≤(2^31+544*(U+1)*(2*U+1))*2^((25*U+45)/46) ∧
      ∀ e, e∈F ↔ RdkClose U e := by
  obtain ⟨F,card,h⟩ := rdk_close_sharp U lo
  refine ⟨F,card.trans (Nat.mul_le_mul_right _ ?_),h⟩
  have le : (25*U+45)/46+1≤2*U+1 := by omega
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left (224*(U+1)) le)
    (2^31+320*(U+1)*(2*U+1))).trans
  exact le_of_eq (by ring)

theorem rdk_close_256 :
    ∃ F : Finset ℕ, F.card≤2^172 ∧ ∀ e, e∈F ↔ RdkClose 256 e := by
  obtain ⟨F,card,ok⟩ := rdk_close 256 (by decide)
  exact ⟨F,card.trans (by decide),ok⟩

#print axioms rdk_contains
#print axioms rdk_below
#print axioms rdk_cover
#print axioms rdk_close_sharp
#print axioms rdk_close
#print axioms rdk_close_256

end FiveSeedForest
