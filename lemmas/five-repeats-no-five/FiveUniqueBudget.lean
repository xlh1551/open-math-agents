import FiveNoFiveExceptionalTail
namespace FiveNoFive
open Finset

def baseOnly (s : Finset ℕ) := (insert 2 s).erase 11
def lowEntries (cs : List Cell) := (terminalEntries cs).filter (fun p => !((p+1)%11==0))
def minimumExponent (p : ℕ) := if p=11 then 2 else 8

theorem reduced_smooth_check {n t m : ℕ} {S : Finset ℕ} (D : Data n S) (l : List (ℕ×ℕ))
    (pass : l.all (smoothPass t m)=true) (support : m≠0 ∧ m.primeFactors⊆baseOnly S) :
    ∀ k∈(l.map Prod.fst).toFinset,k≠0 ∧ (2*k≤t+1 ∨ 2*k-1∉ordinary n S) ∧ k.primeFactors⊆baseOnly S := by
  have ex := known_excluded D l pass ⟨support.1,support.2.trans (erase_subset ..)⟩
  intro k km
  refine ⟨(ex k km).1,(ex k km).2.1,?_⟩
  obtain ⟨⟨_,d⟩,em,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp km)
  have hv := List.all_eq_true.mp pass _ em
  simp only [smoothPass,Bool.and_eq_true,beq_iff_eq] at hv
  exact (Nat.primeFactors_mono (Nat.dvd_of_mod_eq_zero hv.1.2) support.1).trans support.2

theorem minimum_exponents {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,41,79}) (h13 : 13∣n) :
    ∀p∈S,minimumExponent p≤n.factorization p := by
  intro p pm
  have pos := ((D.repeated p).mp pm).1.factorization_pos_of_dvd D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_repeated D pm))
  have entry := pm
  rw [shape] at entry
  simp only [mem_insert,mem_singleton] at entry
  rcases entry with rfl|rfl|rfl|rfl|rfl
  · exact ((by norm_num1 : Nat.Prime 11).pow_dvd_iff_le_factorization D.perfect.2.ne').mp ((D.repeated 11).mp pm).2.2
  · exact (show 8≤512 by decide).trans (Nat.le_of_dvd pos (exp17_512 D h13 pm))
  · exact (show 8≤256 by decide).trans (Nat.le_of_dvd pos (exp19 D pm))
  · exact (show 8≤16 by decide).trans (Nat.le_of_dvd pos (exp41 D pm))
  · exact (show 8≤256 by decide).trans (Nat.le_of_dvd pos (exp79 D pm))

theorem two_eleven_shifts {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (e11 : n.factorization 11=2) :
    ((ordinary n S).filter (fun p => 11∣p+1)).card≤2 := by
  obtain ⟨p,_,_,_,all⟩ := last_eleven D big h13 e11
  have sub : (ordinary n S).filter (fun q => 11∣q+1)⊆{43,p} := by
    intro q qm
    obtain ⟨mem,dv⟩ := mem_filter.mp qm
    simpa only [mem_insert,mem_singleton] using (all q mem).mp dv
  exact (card_le_card sub).trans (card_le_two)

theorem fixed_supplier {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (e11 : n.factorization 11=2) (h373 : 373∣n) :
    ∀q∈ordinary n S, 11∣q+1 → q=43 ∨ q=373 := by
  obtain ⟨p,_,_,_,all⟩ := last_eleven D big h13 e11
  have m : 373∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨by norm_num1,h373,D.perfect.2.ne'⟩,by decide,outside_actual D (by decide)⟩
  have eq := ((all 373 m).mp (by decide)).resolve_left (by decide)
  subst p
  exact fun q qm => (all q qm).mp

theorem tight_branch_mass {n t : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (e11 : n.factorization 11=2) (shape : S={11,17,19,41,79})
    {s : List ℕ} (set : S=s.toFinset) (tp : 2≤t) (cs : List Cell)
    (ok : cs.all (Cell.valid s)=true) (cover : small (ordinary n S) t⊆(cs.flatMap Cell.entries).toFinset)
    (K : Finset ℕ) (known : ∀k∈K,k≠0 ∧ (2*k≤t+1 ∨ 2*k-1∉ordinary n S) ∧ k.primeFactors⊆baseOnly S)
    {delta : ℚ} (cap : 2*((((lowEntries cs).length+2:ℕ):ℚ)/t+terminalRatio t*(geomTotal (baseOnly S)-reciprocal K))≤delta)
    (numeric : (1+1/(2:ℚ)^25)*repeatCeiling S minimumExponent*cellProduct cs<2*(1-delta)) : False := by
  let P := ordinary n S
  have bounds := grouped_bounds D set cs ok (small P t) (filter_subset ..) cover
  have evenShift (p : ℕ) (pm : p∈P) : 2∣p+1 := by
    obtain ⟨mem,p2,_⟩ := Finset.mem_filter.mp pm
    exact even_iff_two_dvd.mp ((Nat.prime_of_mem_primeFactors mem).odd_of_ne_two p2).add_one
  have sub : smallTerminals P (baseOnly S) t ⊆ (lowEntries cs).toFinset := by
    intro p pm
    obtain ⟨lp,base⟩ := mem_filter.mp pm
    have full : p∈smallTerminals P (insert 2 S) t := mem_filter.mpr ⟨lp,base.trans (erase_subset ..)⟩
    have nd : ¬11∣p+1 := fun dv => (mem_erase.mp (base (Nat.mem_primeFactors.mpr
      ⟨by norm_num1,dv,Nat.succ_ne_zero p⟩))).1 rfl
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_toFinset.mp (actual_terminal_cover D set cs ok cover full),?_⟩
    simpa only [Bool.not_eq_true',beq_eq_false_iff_ne] using (fun eq => nd (Nat.dvd_of_mod_eq_zero eq) : (p+1)%11≠0)
  have ct := (card_le_card sub).trans (List.toFinset_card_le ..)
  have high := exceptional_reciprocal (actual_forest D) 11 evenShift tp K known ct (two_eleven_shifts D big h13 e11)
  exact bound_from_mass D big minimumExponent (minimum_exponents D shape h13) (high.trans cap) bounds.2 numeric
end FiveNoFive
