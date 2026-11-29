import FiveNoFiveWideOrder

namespace FiveNoFive

def wideRow (pairs : List (ℕ × ℕ)) (t j rule : ℕ) : Bool :=
  let p := 6*j+1
  let q := 6*t*p+1
  if rule = 0 then pairs.contains (q,p)
  else if rule = 1 then FermatIndexClosure.power 2 18 (7*p) q != q-1
  else
    let x := if rule%2 = 0 then p else q
    let r := rule/2
    decide (1 < r ∧ r < x ∧ r ∣ x)

private theorem proper_factor {x r : ℕ} (xp : x.Prime) (h : 1 < r ∧ r < x ∧ r ∣ x) : False := by
  rcases (Nat.dvd_prime xp).mp h.2.2 with eq|eq <;> omega

theorem wide_row_sound {pairs : List (ℕ × ℕ)} {p q t j rule : ℕ}
    (index : p=6*j+1) (root : q=6*t*p+1) (pp : p.Prime) (qp : q.Prime)
    (bound : 7*p<2^18) (hit : q ∣ 2^(7*p)+1) (row : wideRow pairs t j rule=true) :
    (q,p) ∈ pairs := by
  unfold wideRow at row
  simp only [← index, ← root] at row
  split at row
  · exact List.contains_iff_mem.mp row
  split at row
  · have rem : q ∣ (2^(7*p)%q)+1 := by simpa only [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod] using hit
    have lo := Nat.le_of_dvd (Nat.succ_pos _) rem
    have hi := Nat.mod_lt (2^(7*p)) qp.pos
    rw [FermatIndexClosure.power_eq bound] at row
    simp only [bne_iff_ne] at row
    omega
  split at row <;> exact (proper_factor (by assumption) (of_decide_eq_true row)).elim

def wideRows (pairs : List (ℕ × ℕ)) (t j : ℕ) : List ℕ → Bool
  | [] => true
  | r::rs => wideRow pairs t j r && wideRows pairs t (j+1) rs

def WideSpan (pairs : List (ℕ × ℕ)) (t a b : ℕ) : Prop :=
  ∀ j, a ≤ j → j < b → ∃ r, wideRow pairs t j r=true

theorem wide_rows_sound {pairs : List (ℕ × ℕ)} {t : ℕ} (a : ℕ) (rs : List ℕ)
    (h : wideRows pairs t a rs=true) : WideSpan pairs t a (a+rs.length) := by
  induction rs generalizing a with
  | nil => intro j lo hi; simp at hi; omega
  | cons r rest ih =>
    simp only [wideRows,Bool.and_eq_true] at h
    intro j lo hi
    by_cases eq : j=a
    · exact eq ▸ ⟨r,h.1⟩
    · apply ih (a+1) h.2 j (by omega)
      simp at hi
      omega

theorem wide_splice {pairs : List (ℕ × ℕ)} {t a b c : ℕ} (l : WideSpan pairs t a b)
    (r : WideSpan pairs t b c) : WideSpan pairs t a c :=
  fun j lo hi => if h:j<b then l j lo h else r j (by omega) hi

end FiveNoFive
