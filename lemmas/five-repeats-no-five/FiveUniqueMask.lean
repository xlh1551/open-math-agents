import FiveNoFiveExceptionalTail
namespace FiveNoFive
open Finset

def maskRow (s allow absent : List ℕ) (reserved : List (ℕ×ℕ)) (fixed : Bool) (p r : ℕ) : Bool :=
  if r=0 then allow.contains p
  else if r=1 then absent.contains p
  else if r=2 then reserved.any (fun a => !(p==a.2) && ((p+1)%a.1==0))
  else if r=3 then fixed && !(p==43) && !(p==373) && ((p+1)%11==0)
  else trialPrime r && decide (2<r) && !(s.contains r) && decide (r<p) && ((p+1)%r==0) && !(allow.contains r)

def Masked (s allow absent : List ℕ) (res : List (ℕ×ℕ)) (fixed : Bool) (l : List ℕ) : Prop :=
  ∀p∈l,∃r,maskRow s allow absent res fixed p r=true

def maskRows (s allow absent : List ℕ) (res : List (ℕ×ℕ)) (fixed : Bool) : List ℕ → List ℕ → Bool
  | [],[] => true
  | p::ps,r::rs => maskRow s allow absent res fixed p r && maskRows s allow absent res fixed ps rs
  | _,_ => false

theorem decode_mask {s allow absent ps : List ℕ} {res : List (ℕ×ℕ)} {fixed : Bool} (rs : List ℕ)
    (pass : maskRows s allow absent res fixed ps rs=true) : Masked s allow absent res fixed ps := by
  induction ps generalizing rs with
  | nil => simp [Masked]
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      simp only [maskRows,Bool.and_eq_true] at pass
      intro q qm
      rcases List.mem_cons.mp qm with rfl|tail
      · exact ⟨r,pass.1⟩
      · exact ih rs pass.2 q tail

theorem mask_append {s v a x y : List ℕ} {R : List (ℕ×ℕ)} {b : Bool}
    (h : Masked s v a R b x) (g : Masked s v a R b y) : Masked s v a R b (x++y) :=
  fun p pm => (List.mem_append.mp pm).elim (h p) (g p)

def owns (P : Finset ℕ) (R : List (ℕ×ℕ)) : Prop :=
  ∀ a∈R, ∀p∈P, a.1∣p+1 → p=a.2

theorem mask_cover {n t : ℕ} {S : Finset ℕ} (D : Data n S) {s domain allow absent : List ℕ}
    (set : S=s.toFinset) {R : List (ℕ×ℕ)} {fixed : Bool} (base : small (ordinary n S) t⊆domain.toFinset)
    (neg : ∀q∈absent,¬q∣n) (owned : owns (ordinary n S) R)
    (last : fixed=true → ∀p∈ordinary n S, 11∣p+1 → p=43 ∨ p=373)
    (cert : Masked s allow absent R fixed domain) : small (ordinary n S) t⊆allow.toFinset := by
  have aux (p : ℕ) (pm : p∈ordinary n S) (pt : p≤t) : p∈allow := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      obtain ⟨r,rule⟩ := cert p (List.mem_toFinset.mp (base (mem_filter.mpr ⟨pm,pt⟩)))
      obtain ⟨mem,p2,ns⟩ := mem_filter.mp pm
      obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp mem
      unfold maskRow at rule
      split at rule
      · exact List.contains_iff_mem.mp rule
      split at rule
      · exact (neg p (List.contains_iff_mem.mp rule) pn).elim
      split at rule
      · obtain ⟨a,am,src⟩ := List.any_eq_true.mp rule
        simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq] at src
        exact (src.1 (owned a am p pm (Nat.dvd_of_mod_eq_zero src.2))).elim
      split at rule
      · simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq] at rule
        rcases last rule.1.1.1 p pm (Nat.dvd_of_mod_eq_zero rule.2) with a|b
        · exact (rule.1.1.2 a).elim
        · exact (rule.1.2 b).elim
      · simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq] at rule
        obtain ⟨⟨⟨⟨⟨pr,r2⟩,rs⟩,lt⟩,div⟩,notin⟩ := rule
        have nr : r∉S := by
          intro rm
          have yes := List.contains_iff_mem.mpr (List.mem_toFinset.mp (set ▸ rm))
          simp_all
        have rp := trialPrime_sound pr
        have rn := ordinary_successor D pp p2 ns pn rp (by omega) (Nat.dvd_of_mod_eq_zero div)
        have rm := Nat.mem_primeFactors.mpr ⟨rp,rn,D.perfect.2.ne'⟩
        have yes := List.contains_iff_mem.mpr (ih r lt (mem_filter.mpr ⟨rm,by omega,nr⟩) (by omega))
        rw [yes] at notin
        contradiction
  intro p pm
  exact List.mem_toFinset.mpr (aux p (mem_filter.mp pm).1 (mem_filter.mp pm).2)

theorem ordinary_owner {n a b : ℕ} {S : Finset ℕ} (D : Data n S) (ap : a.Prime)
    (a2 : a≠2) (outA : a∉S) (bp : b.Prime) (b2 : b≠2) (outB : b∉S)
    (bn : b∣n) (div : a∣b+1) : ∀p∈ordinary n S, a∣p+1 → p=b := by
  intro p pm dv
  obtain ⟨mem,p2,ns⟩ := mem_filter.mp pm
  obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp mem
  by_contra ne
  apply separated D mem (Nat.mem_primeFactors.mpr ⟨bp,bn,D.perfect.2.ne'⟩) ne ap a2 outA
  · simpa only [simple D pp p2 pn ns,pow_one,Nat.add_comm 1] using dv
  · simpa only [simple D bp b2 bn outB,pow_one,Nat.add_comm 1] using div
end FiveNoFive
