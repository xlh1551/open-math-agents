import FiveNoFiveTerminalMass
import FiveNoFiveConditional
namespace FiveNoFive
open Finset

def Row (s v : List ℕ) (missing p r : ℕ) : Prop := p∈v ∨ p∈s ∨ p=1 ∨ p=missing ∨ (p≠13 ∧ 7∣p+1) ∨
  (1<r ∧ r<p ∧ r∣p) ∨ (r.Prime ∧ 2<r ∧ r∉s ∧ r<p ∧ r∣p+1 ∧ (r∉v ∨ r^2∣p+1))
instance (s v : List ℕ) (missing p r : ℕ) : Decidable (Row s v missing p r) := by unfold Row;infer_instance

def trialPrime (r : ℕ) : Bool := decide (2≤r) && (List.range (Nat.sqrt r+1)).all (fun i => decide (i<2) || !(r%i==0))

theorem trialPrime_sound {r : ℕ} (h : trialPrime r=true) : r.Prime := by
  simp only [trialPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1,?_⟩
  intro i lo hi dv
  have v := h.2 i (List.mem_range.mpr (by omega))
  simp only [decide_eq_false (by omega : ¬i<2),Bool.false_or,Nat.mod_eq_zero_of_dvd dv,beq_self_eq_true] at v
  contradiction

def rowBool (s v : List ℕ) (missing p r : ℕ) : Bool :=
  if r=0 then v.contains p || s.contains p || (p==1) || (p==missing)
  else if r=1 then !(p==13) && ((p+1)%7==0)
  else if p%r=0 then decide (1<r) && decide (r<p)
  else trialPrime r && decide (2<r) && !(s.contains r) && decide (r<p) &&
    ((p+1)%r==0) && (!(v.contains r) || ((p+1)%(r^2)==0))

theorem rowBool_sound {s v : List ℕ} {missing p r : ℕ} (h : rowBool s v missing p r=true) : Row s v missing p r := by
  unfold rowBool at h
  split at h
  · simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at h
    unfold Row;tauto
  · split at h
    · simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq] at h
      unfold Row;exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,Nat.dvd_of_mod_eq_zero h.2⟩))))
    split at h
    next dv =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2,Nat.dvd_of_mod_eq_zero dv⟩)))))
    next =>
      simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨pr,lo⟩,ns⟩,lt⟩,dv⟩,why⟩ := h
      have noMem {l : List ℕ} (h : l.contains r=false) : r∉l := fun mem => by
        rw [List.contains_iff_mem.mpr mem] at h; contradiction
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trialPrime_sound pr,lo,noMem ns,lt,Nat.dvd_of_mod_eq_zero dv,why.imp noMem Nat.dvd_of_mod_eq_zero⟩)))))

def validRows (s v : List ℕ) (missing k : ℕ) : List ℕ → Bool
  | [] => true
  | r::tail => rowBool s v missing (6*k+1) r && validRows s v missing (k+1) tail

def Span (s v : List ℕ) (missing a b : ℕ) := ∀k, a≤k → k<b → ∃r, Row s v missing (6*k+1) r

theorem rows_sound {s v : List ℕ} {missing : ℕ} (a : ℕ) (rs : List ℕ) (h : validRows s v missing a rs=true) :
    Span s v missing a (a+rs.length) := by
  induction rs generalizing a with
  | nil => intro k lo hi;simp at hi;omega
  | cons r rest ih =>
    simp only [validRows,Bool.and_eq_true] at h
    intro k lo hi
    by_cases eq : k=a
    · exact eq ▸ ⟨r,rowBool_sound h.1⟩
    · exact ih (a+1) h.2 k (by omega) (by simp only [List.length_cons] at hi;omega)

theorem splice {s v : List ℕ} {missing a b c : ℕ} (l : Span s v missing a b) (r : Span s v missing b c) : Span s v missing a c :=
  fun k lo hi => if h:k<b then l k lo h else r k (by omega) hi

theorem low_table {n : ℕ} {S : Finset ℕ} (D : Data n S) {missing t N : ℕ} (no : ¬missing∣n) (h13 : 13∣n) (grid : t/6<N)
    {s v : List ℕ} (set : S=s.toFinset) (three : 3∈v)
    (cert : Span s v missing 0 N) : small (ordinary n S) t ⊆ v.toFinset := by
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
