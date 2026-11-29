import FiveNoFiveForced
namespace FiveNoFive
open Finset

/-- All entries in a nonsingleton cell would supply the same ordinary prime. -/
structure Cell where
  leader : ℕ
  child : ℕ
  entries : List ℕ

def Cell.valid (s : List ℕ) (c : Cell) : Bool :=
  decide (0<c.leader) && (if c.child=0 then c.entries==[c.leader] else
    trialPrime c.child && decide (2<c.child) && !(s.contains c.child) &&
    c.entries.all (fun p => decide (c.leader≤p) && ((p+1)%c.child==0)))

theorem cell_bounds {n : ℕ} {S : Finset ℕ} (D : Data n S) {s : List ℕ} (hs : S=s.toFinset)
    (c : Cell) (valid : c.valid s=true) (A : Finset ℕ)
    (actual : A⊆ordinary n S) (inside : A⊆c.entries.toFinset) :
    A.card≤1 ∧ abundance A≤1+1/(c.leader:ℚ) := by
  simp only [Cell.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨lp,rule⟩ := valid
  have basics : (∀p∈A,c.leader≤p) ∧ A.card≤1 := by
    split at rule
    · have eq := beq_iff_eq.mp rule
      have singleton : A⊆{c.leader} := by simpa [eq] using inside
      exact ⟨fun p pm => (Finset.mem_singleton.mp (singleton pm)).ge,
        (Finset.card_le_card singleton).trans_eq (Finset.card_singleton _)⟩
    · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at rule
      obtain ⟨⟨⟨pr,gt⟩,none⟩,members⟩ := rule
      have ns : c.child∉S := by
        intro mem
        have contains := List.contains_iff_mem.mpr (List.mem_toFinset.mp (hs ▸ mem))
        rw [contains] at none
        contradiction
      have entry (p : ℕ) (pm : p∈A) : c.leader≤p ∧ c.child∣p+1 := by
        have one := members p (List.mem_toFinset.mp (inside pm))
        exact ⟨one.1,Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp one.2)⟩
      refine ⟨fun p pm => (entry p pm).1,Finset.card_le_one.mpr ?_⟩
      intro p pm q qm
      by_contra ne
      have shifted (x : ℕ) (xm : x∈A) : x∈n.primeFactors ∧ c.child∣1+x^n.factorization x := by
        obtain ⟨mem,x2,nS⟩ := Finset.mem_filter.mp (actual xm)
        refine ⟨mem,?_⟩
        rw [simple D (Nat.prime_of_mem_primeFactors mem) x2 (Nat.dvd_of_mem_primeFactors mem) nS,pow_one,Nat.add_comm 1]
        exact (entry x xm).2
      exact separated D (shifted p pm).1 (shifted q qm).1 ne (trialPrime_sound pr) (by omega)
        ns (shifted p pm).2 (shifted q qm).2
  refine ⟨basics.2,?_⟩
  rcases A.eq_empty_or_nonempty with eq|⟨p,pm⟩
  · simp only [eq,abundance,Finset.prod_empty];exact le_add_of_nonneg_right (by positivity)
  · have one : A={p} := Finset.eq_singleton_iff_unique_mem.mpr ⟨pm,fun x xm => Finset.card_le_one.mp basics.2 x xm p pm⟩
    have le : (c.leader:ℚ)≤p := by exact_mod_cast basics.1 p pm
    simp only [one,abundance,Finset.prod_singleton]
    exact add_le_add_right (one_div_le_one_div_of_le (by exact_mod_cast lp) le) _

def cellProduct (cs : List Cell) : ℚ := (cs.map (fun c => (1:ℚ)+1/(c.leader:ℚ))).prod

theorem grouped_bounds {n : ℕ} {S : Finset ℕ} (D : Data n S) {s : List ℕ} (hs : S=s.toFinset)
    (cs : List Cell) (valid : cs.all (Cell.valid s)=true) (A : Finset ℕ)
    (actual : A⊆ordinary n S) (inside : A⊆(cs.flatMap Cell.entries).toFinset) :
    A.card≤cs.length ∧ abundance A≤cellProduct cs := by
  classical
  induction cs generalizing A with
  | nil =>
    have empty : A=∅ := by simpa using inside
    simp [empty,abundance,cellProduct]
  | cons c rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    let L := A.filter (fun p => p∈c.entries)
    let R := A.filter (fun p => p∉c.entries)
    have l := cell_bounds D hs c valid.1 L ((filter_subset ..).trans actual)
      (fun p pm => List.mem_toFinset.mpr (mem_filter.mp pm).2)
    have rinc : R⊆(rest.flatMap Cell.entries).toFinset := by
      intro p pm
      obtain ⟨ap,nc⟩ := mem_filter.mp pm
      have both := List.mem_toFinset.mp (inside ap)
      simp only [List.flatMap_cons,List.mem_append] at both
      exact List.mem_toFinset.mpr (both.resolve_left nc)
    have r := ih valid.2 R ((filter_subset ..).trans actual) rinc
    have prod : abundance L*abundance R=abundance A := Finset.prod_filter_mul_prod_filter_not A (fun p => p∈c.entries) _
    have card : L.card+R.card=A.card := Finset.card_filter_add_card_filter_not ..
    refine ⟨by simp only [List.length_cons];omega,?_⟩
    rw [←prod]
    simpa only [cellProduct,List.map_cons,List.prod_cons] using (mul_le_mul l.2 r.2
      (by unfold abundance;positivity) (by positivity))

end FiveNoFive
