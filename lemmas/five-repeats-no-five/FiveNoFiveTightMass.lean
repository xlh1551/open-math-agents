import FiveNoFiveSixForced
namespace FiveNoFive
open Finset

def terminalEntries (cs : List Cell) : List ℕ :=
  (cs.filter (fun c => c.child==0)).flatMap Cell.entries

theorem actual_terminal_cover {n t : ℕ} {S : Finset ℕ} (D : Data n S)
    {s : List ℕ} (shape : S=s.toFinset) (cs : List Cell) (ok : cs.all (Cell.valid s)=true)
    (cover : small (ordinary n S) t⊆(cs.flatMap Cell.entries).toFinset) :
    smallTerminals (ordinary n S) (insert 2 S) t ⊆ (terminalEntries cs).toFinset := by
  intro p pm
  obtain ⟨ps,sm⟩ := mem_filter.mp pm
  obtain ⟨c,cm,pc⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (cover ps))
  have valid := List.all_eq_true.mp ok c cm
  by_cases eq : c.child=0
  · exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c,List.mem_filter.mpr ⟨cm,beq_iff_eq.mpr eq⟩,pc⟩)
  · simp only [Cell.valid,Bool.and_eq_true,if_neg eq,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at valid
    obtain ⟨_,⟨⟨⟨prime,gt⟩,notin⟩,all⟩⟩ := valid
    have div := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (all p pc).2)
    have member := sm (Nat.mem_primeFactors.mpr ⟨trialPrime_sound prime,div,Nat.succ_ne_zero p⟩)
    rcases mem_insert.mp member with e|m
    · omega
    · have hm : s.contains c.child=true := List.contains_iff_mem.mpr (List.mem_toFinset.mp (shape ▸ m))
      simp_all

def smoothPass (t m : ℕ) (a : ℕ×ℕ) : Bool :=
  decide (0<a.1) && (m%a.1==0) && (decide (2*a.1≤t+1) || ((2*a.1-1)%3==2) ||
    (decide (1<a.2) && decide (a.2<2*a.1-1) && ((2*a.1-1)%a.2==0)))

theorem known_excluded {n t m : ℕ} {S : Finset ℕ} (D : Data n S) (l : List (ℕ×ℕ))
    (pass : l.all (smoothPass t m)=true) (support : m≠0 ∧ m.primeFactors⊆insert 2 S) :
    ∀ k∈(l.map Prod.fst).toFinset,k≠0 ∧ (2*k≤t+1 ∨ 2*k-1∉ordinary n S) ∧ k.primeFactors⊆insert 2 S := by
  intro k km
  obtain ⟨⟨_,d⟩,em,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp km)
  have one := List.all_eq_true.mp pass _ em
  simp only [smoothPass,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at one
  refine ⟨one.1.1.ne',?_,(Nat.primeFactors_mono (Nat.dvd_of_mod_eq_zero one.1.2) support.1).trans support.2⟩
  rcases one.2 with (le|mod)|⟨⟨lt,gt⟩,div⟩
  · exact Or.inl le
  · right
    rintro mem
    obtain ⟨pm,p2,ns⟩ := mem_filter.mp mem
    exact D.simpleResidue _ pm p2 (simple D (Nat.prime_of_mem_primeFactors pm) p2 (Nat.dvd_of_mem_primeFactors pm) ns) mod
  · right
    intro mem
    have pr := Nat.prime_of_mem_primeFactors (mem_filter.mp mem).1
    rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero div) with e|e <;> omega

theorem group_mass_sharp {n t : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    {s : List ℕ} (set : S=s.toFinset) (tp : 2≤t) (e : ℕ → ℕ) (floor : ∀p∈S,e p≤n.factorization p) (cs : List Cell)
    (ok : cs.all (Cell.valid s)=true) (cover : small (ordinary n S) t⊆(cs.flatMap Cell.entries).toFinset)
    (K : Finset ℕ) (known : ∀k∈K,k≠0 ∧ (2*k≤t+1 ∨ 2*k-1∉ordinary n S) ∧ k.primeFactors⊆insert 2 S)
    {delta : ℚ} (cap : 2*(((terminalEntries cs).length:ℚ)/t+terminalRatio t*(geomTotal (insert 2 S)-reciprocal K))≤delta)
    (numeric : (1+1/(2:ℚ)^25)*repeatCeiling S e*cellProduct cs<2*(1-delta)) : False := by
  let P := ordinary n S
  let A := small P t
  have bounds := grouped_bounds D set cs ok A (filter_subset ..) cover
  have evenShift (p : ℕ) (pm : p∈P) : 2∣p+1 := by
    obtain ⟨mem,p2,_⟩ := Finset.mem_filter.mp pm
    exact even_iff_two_dvd.mp ((Nat.prime_of_mem_primeFactors mem).odd_of_ne_two p2).add_one
  have ct := (card_le_card (actual_terminal_cover D set cs ok cover)).trans (List.toFinset_card_le ..)
  have hi := sharp_high_reciprocal (actual_forest D) evenShift tp K known ct
  exact bound_from_mass D big e floor (le_trans hi cap) bounds.2 numeric
theorem reciprocal_increasing (l : List ℕ) (sorted : l.IsChain (· < ·)) :
    reciprocal l.toFinset=(l.map (fun k : ℕ => 1/(k:ℚ))).sum := by
  exact List.sum_toFinset _ (sorted.sortedLT.nodup)
end FiveNoFive
