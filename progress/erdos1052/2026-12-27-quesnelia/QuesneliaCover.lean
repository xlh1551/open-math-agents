import QuesneliaCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M P N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def QsnOff (U G e j : ℕ) : Prop :=
  elmDistance e (2*j)≤U ∧ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 2*p<r ∧ e=p*r ∧
    (elmDistance e (2*j)+(r-2*p)≤G ∨ (2*j≤e ∧ r-2*p≤G))

def QsnClose (U e : ℕ) : Prop :=
  PrtClose U e ∨ ∃ d, PoppyBad e d ∧ QsnOff U (2*U) e (bayWidth d)

theorem qsn_contains (h : PrtClose U e) : QsnClose U e := Or.inl h

theorem qsn_off (bad : PoppyBad e d) (off : QsnOff U G e (bayWidth d))
    (base : 7≤A) (ka : K≤A) (ub : U≤2*K) (span : G≤A+K) :
    Nat.log 2 e≤2*A+1 ∨ e∈qsnTail A K U := by
  obtain ⟨le,p,r,pp,rp,near,fac,win⟩ := off
  by_cases large : 2^A≤p
  · exact Or.inr (qsn_mem bad pp rp fac near base ka large le ub (by omega))
  exact Or.inl (qsn_small_log ka pp rp fac (lt_of_not_ge large) (by omega))

theorem qsn_cover (hit : QsnClose U e) (base : 7≤A) (budget : 3*K+4≤2*A)
    (ub : U≤2*K) (eq : A+K=2*U) :
    e∈oncSet (2*A+1) U ∪ (prtTail A K U ∪ qsnTail A K U) := by
  rcases hit with ⟨p,r,d,pp,rp,near,fac,bad,le,win⟩|⟨d,bad,off⟩
  · by_cases large : 2^A≤p
    · exact mem_union_right _ (mem_union_left _
        (prt_mem bad pp rp fac near budget large le ub (by rw [eq];exact win)))
    have h := prt_small_log budget pp rp fac (lt_of_not_ge large) (by omega)
    exact mem_union_left _ (onc_mem.mpr ⟨by omega,d,bad,le⟩)
  rcases qsn_off bad off base (by omega : K≤A) ub eq.ge with small|tail
  · exact mem_union_left _ (onc_mem.mpr ⟨small,d,bad,off.1⟩)
  exact mem_union_right _ (mem_union_right _ tail)

theorem qsn_close (U : ℕ) (lo : 8≤U) :
    ∃ F : Finset ℕ, F.card≤(2^31+320*(U+1)*(2*U+1))*2^((25*U+45)/46) ∧
      ∀ e, e∈F ↔ QsnClose U e := by
  let K := (25*U+45)/46
  let A := 2*U-K
  have base : 7≤A := by unfold A K;omega
  have budget : 3*K+4≤2*A := by unfold A K;omega
  have ub : U≤2*K := by unfold K;omega
  have eq : A+K=2*U := by unfold A K;omega
  have cap : (5*((2*A+1+U-12)/2)+17)/18≤K := by unfold A K;omega
  refine ⟨(oncSet (2*A+1) U ∪ (prtTail A K U ∪ qsnTail A K U)).filter (QsnClose U),?_,?_⟩
  · apply (card_filter_le _ _).trans
    apply (card_union_le _ _).trans
    rw [add_mul]
    apply Nat.add_le_add
    · rw [←pow_add]
      exact (onc_card _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left cap 31))
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (prt_tail_card A K U) (qsn_tail_card A K U)).trans
    rw [eq]
    change _ ≤ 320*(U+1)*(2*U+1)*2^K
    exact le_of_eq (by ring)
  intro e
  rw [mem_filter]
  exact ⟨And.right,fun hit => ⟨qsn_cover hit base budget ub eq,hit⟩⟩

theorem qsn_close_256 :
    ∃ F : Finset ℕ, F.card≤2^172 ∧ ∀ e, e∈F ↔ QsnClose 256 e := by
  obtain ⟨F,card,ok⟩ := qsn_close 256 (by decide)
  exact ⟨F,card.trans (by decide),ok⟩

#print axioms qsn_contains
#print axioms qsn_off
#print axioms qsn_cover
#print axioms qsn_close
#print axioms qsn_close_256

end FiveSeedForest
