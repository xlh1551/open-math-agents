import YaconSupport

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

section
def ztScale (R i : ℕ) : ℕ := R*4^i

theorem zt_pos (pos : 0<R) (i : ℕ) : 0<ztScale R i := by
  unfold ztScale
  positivity

theorem zt_succ (R i : ℕ) : ztScale R (i+1)=4*ztScale R i := by
  unfold ztScale
  rw [pow_succ]
  ring

theorem zt_mono (R : ℕ) (le : i≤j) : ztScale R i≤ztScale R j :=
  Nat.mul_le_mul_left R (Nat.pow_le_pow_right (by decide) le)

theorem zt_separate (R : ℕ) (lt : i<j) : 4*ztScale R i≤ztScale R j := by
  rw [←zt_succ]
  exact zt_mono R lt

theorem zt_sum (pos : 0<R) (i : ℕ) :
    (∑ j ∈ range i, 3*ztScale R j)<ztScale R i := by
  induction i with
  | zero => simpa using zt_pos pos 0
  | succ i ih =>
    rw [sum_range_succ,zt_succ]
    omega
end

section
variable {I P : Finset ℕ} {x y : ℕ → ℕ}

def ZtIntervals (R : ℕ) (I P : Finset ℕ) (x y : ℕ → ℕ) : Prop :=
  ∀ i ∈ I, x i ∈ P ∧ y i ∈ P ∧ x i+ztScale R i≤y i ∧ y i<x i+3*ztScale R i

theorem zt_new (pos : 0<R) (edges : ZtIntervals R I P x y) (hi : i ∈ I) :
    ∃ z : ℕ, z ∈ Ico (x i) (y i) ∧
      ∀ j ∈ I, j< i → z ∉ Ico (x j) (y j) := by
  let J := I.filter (· < i)
  let F := fun j => Ico (x j) (y j)
  have sub : J ⊆ range i := fun _ hj => mem_range.mpr (mem_filter.mp hj).2
  have bound : (J.biUnion F).card < (F i).card := by
    calc
      _ ≤ ∑ j ∈ J, (F j).card := card_biUnion_le
      _ ≤ ∑ j ∈ J, 3*ztScale R j := by
        apply sum_le_sum
        intro j hj
        have := (edges j (mem_filter.mp hj).1).2.2.2
        simp only [F,Nat.card_Ico]
        omega
      _ ≤ ∑ j ∈ range i, 3*ztScale R j := sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => Nat.zero_le _)
      _ < ztScale R i := zt_sum pos i
      _ ≤ (F i).card := by
        have := (edges i hi).2.2.1
        simp only [F,Nat.card_Ico]
        omega
  obtain ⟨z,hz,no⟩ := exists_mem_notMem_of_card_lt_card bound
  exact ⟨z,hz,fun j hj lt mem => no (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,lt⟩,mem⟩)⟩
end

section
variable {I P : Finset ℕ} {x y : ℕ → ℕ}

theorem zt_endpoint (pos : 0<R) (edges : ZtIntervals R I P x y) (hi : i ∈ I) :
    ∃ t ∈ P, t ∈ Ico (x i) (y i) ∧
      ∀ j ∈ I, j< i → t ∉ Ico (x j) (y j) := by
  obtain ⟨z,hz,no⟩ := zt_new pos edges hi
  obtain ⟨xl,yl⟩ := mem_Ico.mp hz
  let Q := P.filter (· ≤ z)
  have inQ : x i ∈ Q := mem_filter.mpr ⟨(edges i hi).1,xl⟩
  have ne : Q.Nonempty := ⟨_,inQ⟩
  obtain ⟨mem,le⟩ := mem_filter.mp (Q.max'_mem ne)
  refine ⟨Q.max' ne,mem,mem_Ico.mpr ⟨Q.le_max' _ inQ,le.trans_lt yl⟩,?_⟩
  intro j hj ji both
  obtain ⟨a,b⟩ := mem_Ico.mp both
  apply no j hj ji
  refine mem_Ico.mpr ⟨a.trans le,?_⟩
  by_contra! small
  exact (not_lt_of_ge (Q.le_max' _ (mem_filter.mpr ⟨(edges j hj).2.1,small⟩))) b

theorem zt_distinct (pos : 0<R) (edges : ZtIntervals R I P x y) (pn : P.Nonempty) :
    I.card+1≤P.card := by
  choose! t mem loc free using fun i (hi : i ∈ I) => zt_endpoint pos edges hi
  have maps : Set.MapsTo t (I : Set ℕ) (↑(P.erase (P.max' pn)) : Set ℕ) := by
    intro i hi
    have lt := (mem_Ico.mp (loc i hi)).2
    have le := P.le_max' _ (edges i hi).2.1
    exact mem_erase.mpr ⟨(lt.trans_le le).ne,mem i hi⟩
  suffices le : I.card≤(P.erase (P.max' pn)).card by
    rw [card_erase_of_mem (P.max'_mem pn)] at le
    have := card_pos.mpr pn
    omega
  apply card_le_card_of_injOn t maps
  intro i hi j hj eq
  rcases lt_trichotomy i j with lt|same|gt
  · exact (free j hj i hi lt (eq ▸ loc i hi)).elim
  · exact same
  exact (free i hi j hj gt (eq.symm ▸ loc j hj)).elim

def ZtDistance (P : Finset ℕ) (t : ℕ) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, a+t≤b ∧ b<a+3*t

theorem zt_count (pos : 0<R) (reach : ∀ i ∈ I, ZtDistance P (ztScale R i)) :
    P.Nonempty → I.card+1≤P.card := by
  have entries : ∀ i ∈ I, ∃ a b, a ∈ P ∧ b ∈ P ∧
      a+ztScale R i≤b ∧ b<a+3*ztScale R i := by
    intro i hi
    obtain ⟨a,ha,b,hb,dist⟩ := reach i hi
    exact ⟨a,b,ha,hb,dist⟩
  choose! a b am bm lo high using entries
  exact zt_distinct (x:=a) (y:=b) pos fun i hi => ⟨am i hi,bm i hi,lo i hi,high i hi⟩
end

#print axioms zt_pos
#print axioms zt_succ
#print axioms zt_mono
#print axioms zt_separate
#print axioms zt_sum
#print axioms zt_new
#print axioms zt_endpoint
#print axioms zt_distinct
#print axioms zt_count

end FiveSeedForest
