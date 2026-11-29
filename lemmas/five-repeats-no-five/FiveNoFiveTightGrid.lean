import FiveNoFiveSixForced
namespace FiveNoFive
open Finset
def tightRow (s v : List ℕ) (flag : Bool) (missing p r : ℕ) : Bool :=
  if r=4 then !(p==73) && ((p+1)%37==0) else deepRow s v flag missing p r
theorem tight_sound {s v : List ℕ} {flag : Bool} {missing p r : ℕ} (h : tightRow s v flag missing p r=true) :
    Row s v missing p r ∨ (BadAnchor flag p ∨ (p≠73 ∧ 37∣p+1)) := by
  unfold tightRow at h
  split at h
  · simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq] at h
    exact Or.inr (Or.inr ⟨h.1,Nat.dvd_of_mod_eq_zero h.2⟩)
  · exact (deep_sound h).imp_right Or.inl
def tightRows (s v : List ℕ) (flag : Bool) (missing k : ℕ) : List ℕ → Bool
  | [] => true
  | r::rs => tightRow s v flag missing (6*k+1) r && tightRows s v flag missing (k+1) rs

def TightSpan (s v : List ℕ) (flag : Bool) (missing a b : ℕ) := ∀k, a≤k → k<b →
  ∃r, Row s v missing (6*k+1) r ∨ (BadAnchor flag (6*k+1) ∨ (6*k+1≠73 ∧ 37∣(6*k+1)+1))

theorem tight_rows_sound {s v : List ℕ} {flag : Bool} {missing : ℕ} (a : ℕ) (rs : List ℕ)
    (h : tightRows s v flag missing a rs=true) : TightSpan s v flag missing a (a+rs.length) := by
  induction rs generalizing a with
  | nil => intro k lo hi;simp at hi;omega
  | cons r rest ih =>
    simp only [tightRows,Bool.and_eq_true] at h
    intro k lo hi
    by_cases eq : k=a
    · exact eq ▸ ⟨r,tight_sound h.1⟩
    · exact ih (a+1) h.2 k (by omega) (by simp only [List.length_cons] at hi;omega)

theorem tight_splice {s v : List ℕ} {flag : Bool} {missing a b c : ℕ}
    (l : TightSpan s v flag missing a b) (r : TightSpan s v flag missing b c) : TightSpan s v flag missing a c :=
  fun k lo hi => if h:k<b then l k lo h else r k (by omega) hi

theorem low_tight {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n) {flag : Bool} (mode : flag=true → n.factorization 11=2) {missing t N : ℕ} (no : ¬missing∣n) (h13 : 13∣n) (grid : t/6<N)
    {s v : List ℕ} (set : S=s.toFinset) (three : 3∈v)
    (cert : TightSpan s v flag missing 0 N) : small (ordinary n S) t ⊆ v.toFinset := by
  have low (p : ℕ) (le : p≤t) (pm : p∈ordinary n S) : p∈v := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      obtain ⟨mem,p2,ns⟩ := Finset.mem_filter.mp pm
      obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp mem
      by_cases eq : p=3
      · exact eq ▸ three
      have r3 := D.simpleResidue p mem p2 (simple D pp p2 pn ns)
      have nd : ¬ 3∣p := fun dv => eq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp dv).symm
      have po := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
      have ex : 6*(p/6)+1=p := by omega
      obtain ⟨r,row⟩ := cert (p/6) (by omega) (by omega)
      rw [ex] at row
      rcases row with row|bad
      swap
      · rcases bad with bad|⟨ne,dv⟩
        swap
        · have ep := simple D pp p2 pn ns
          have h73 := (six_forced D big h13).2.2.2.2.2
          exact (ne (unique_parent_of_37 D h73 mem (by simpa only [ep,pow_one,Nat.add_comm 1] using dv))).elim
        have impossible := extra_block D big h13 (mem_filter.mpr ⟨mem,p2,ns⟩)
        exact (impossible (bad.imp_right (fun h => ⟨mode h.1,h.2⟩))).elim
      rcases row with keep|inS|one|missingEq|⟨ne7,div7⟩|⟨rb,rp,rd⟩|⟨rp,r2,rs,lt,dv,why⟩
      · exact keep
      · exact (ns (set ▸ List.mem_toFinset.mpr inS)).elim
      · exact (pp.ne_one one).elim
      · exact (no (missingEq ▸ pn)).elim
      · have div : 7∣1+p^n.factorization p := by
          simpa only [simple D pp p2 pn ns,pow_one,Nat.add_comm 1] using div7
        exact (ne7 (unique_parent_of_seven D h13 mem div)).elim
      · rcases (Nat.dvd_prime pp).mp rd with e|e <;> omega
      · have rn := ordinary_successor D pp p2 ns pn rp (by omega) dv
        have outside : r∉S := by simpa only [set,List.mem_toFinset] using rs
        have rm := Nat.mem_primeFactors.mpr ⟨rp,rn,D.perfect.2.ne'⟩
        rcases why with miss|sq
        · exact (miss (ih r lt (by omega) (Finset.mem_filter.mpr ⟨rm,by omega,outside⟩))).elim
        · have sh := shift D mem
          rw [simple D pp p2 pn ns,pow_one,Nat.add_comm 1] at sh
          have cop := Nat.coprime_two_right.mpr (rp.odd_of_ne_two (by omega))
          exact (outside ((D.repeated r).mpr ⟨rp,by omega,(cop.pow_left 2).dvd_of_dvd_mul_left (sq.trans sh)⟩)).elim
  intro p pm
  exact List.mem_toFinset.mpr (low p (Finset.mem_filter.mp pm).2 (Finset.mem_filter.mp pm).1)
end FiveNoFive
