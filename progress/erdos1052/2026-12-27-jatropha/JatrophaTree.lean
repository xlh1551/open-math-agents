import IsatisWide

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def jtrStart (l m p : ℕ) : Bool :=
  decide (48≤m) &&
    (let u := 2*m-73
     let q := istQ (p^2/2^(m+2))
     (q%120 == istResidue m u) && decide (q<2^m) &&
       decide (2^(m+2)*(q-1)<(p+1)^2) && istSquares l m q u && istLift q u 82 0 0)

theorem jtr_start (H : IstData e d j h u m q) (hl : l=h%60)
    (lo : 48≤m) (rel : u=2*m-73) :
    jtrStart l m (jsnTop d j h m)=true := by
  obtain ⟨_,exactQ,hi⟩ := ist_gate H rfl
  simp only [jtrStart,exactQ,←rel,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨lo,⟨⟨⟨ist_phase H,H.upper⟩,hi⟩,ist_squares H hl⟩,?_⟩
  simpa only [pow_zero,Nat.mod_one] using ist_lift (i:=0) (s:=82) H H.room

def jtrRun (l : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,k,p,_ => jtrStart l k p
  | s+1,k,p,r => jtrStart l k p ||
    jtrRun l s (k+1) (2*p) (hlsTick r) ||
    (r == 0 && hlsHigh l (k+1) (2*p+1) && jtrRun l s (k+1) (2*p+1) 0)

def jtrTree (l s k p : ℕ) : Bool :=
  endiveDigit (hlsC k p) && (if 2<k ∧ p%2=0 then true else hlsHigh l k p) &&
    jtrRun l s k p (hlsWait (hlsC k p))

def jtrAll (l : ℕ) : Bool :=
  (List.range 4).all fun i => !(jtrTree l 49 2 (4+i))

theorem jtr_split (start : 2≤k) (hk : jtrStart l k p=false)
    (a : jtrTree l s (k+1) (2*p)=false) (b : jtrTree l s (k+1) (2*p+1)=false) :
    jtrTree l (s+1) k p=false := by
  by_contra! no
  have hit : jtrTree l (s+1) k p=true := by simpa using no
  rw [jtrTree,Bool.and_eq_true,Bool.and_eq_true,jtrRun,hk,Bool.false_or,
    Bool.or_eq_true] at hit
  obtain ⟨⟨dig,_⟩,left|right⟩ := hit
  · obtain ⟨ok,eq⟩ := hls_zero dig
    rw [jtrTree,ok,if_pos (by omega : 2<k+1 ∧ 2*p%2=0),eq,left] at a
    contradiction
  rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at right
  obtain ⟨⟨zero,test⟩,child⟩ := right
  rw [jtrTree,hls_one zero,if_neg (by omega : ¬(2<k+1 ∧ (2*p+1)%2=0)),test,
    show hlsWait 0=0 by rfl,child] at b
  contradiction

theorem jtr_all (a : jtrTree l 49 2 4=false) (b : jtrTree l 49 2 5=false)
    (c : jtrTree l 49 2 6=false) (d : jtrTree l 49 2 7=false) : jtrAll l=true := by
  have r : List.range 4 = [0,1,2,3] := by decide
  rw [jtrAll,r]
  simp [a,b,c,d]

theorem jtr_tree (bad : PoppyBad e d)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q) (hl : l=bayHeight d%60)
    (lo : 48≤m) (rel : u=2*m-73)
    (start : 2≤k) (lt : k≤m) (s : ℕ) (le : m≤k+s) :
    jtrTree l s k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
  induction s generalizing k with
  | zero =>
    have old := ist_high bad H hl (by omega : k≤m)
    rw [oleHigh,Bool.and_eq_true] at old
    rw [jtrTree,Bool.and_eq_true,Bool.and_eq_true,jtrRun]
    refine ⟨⟨old.1,?_⟩,(by rw [show k=m by omega]; exact jtr_start H hl lo rel)⟩
    split
    · rfl
    exact hls_high old.2
  | succ s ih =>
    have old := ist_high bad H hl (by omega : k≤m)
    rw [oleHigh,Bool.and_eq_true] at old
    rw [jtrTree,Bool.and_eq_true,Bool.and_eq_true,jtrRun,Bool.or_eq_true,Bool.or_eq_true]
    refine ⟨⟨old.1,?_⟩,?_⟩
    · split
      · rfl
      exact hls_high old.2
    by_cases eq : k=m
    · exact Or.inl (Or.inl (by rw [eq];exact jtr_start H hl lo rel))
    obtain ⟨i,hi,child⟩ := ist_top bad H (by omega : k+1≤m)
    have step := ih (k:=k+1) (by omega) (by omega) (by omega)
    rw [jtrTree,Bool.and_eq_true,child] at step
    have hit := step.2
    have bit : i=0 ∨ i=1 := by
      unfold hlsTop at hi
      split at hi <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hi <;> omega
    rcases bit with rfl|rfl
    · have dg : endiveDigit (hlsC k (jsnTop d (bayWidth d) (bayHeight d) k))=true := old.1
      rw [add_zero,(hls_zero dg).2] at hit
      exact Or.inl (Or.inr hit)
    have zero := hls_can_one hi
    rw [hls_one zero,show hlsWait 0=0 by rfl] at hit
    have prime := hls_high (ist_prime bad H hl (by omega : k+1≤m))
    rw [child] at prime
    right
    rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨zero,prime⟩,hit⟩

#print axioms jtr_start
#print axioms jtr_split
#print axioms jtr_all
#print axioms jtr_tree

end FiveSeedForest
