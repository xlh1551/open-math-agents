import RuelliaClassify

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rll_find (F : ℕ → ℕ) (pos : F t≠0) (zero : F k=0) (le : k≤t) :
    ∃ a, k≤a ∧ a<t ∧ F a=0 ∧ F (a+1)≠0 := by
  suffices ∀ b i : ℕ, i+b=t → F i=0 → ∃ a, i≤a ∧ a<t ∧ F a=0 ∧ F (a+1)≠0 from
    this (t-k) k (by omega) zero
  intro b
  induction b with
  | zero =>
    intro i eq z
    rw [Nat.add_zero] at eq
    exact (pos (eq ▸ z)).elim
  | succ b ih =>
    intro i eq z
    by_cases nx : F (i+1)=0
    · obtain ⟨a,lo,hi,h,hn⟩ := ih (i+1) (by omega) nx
      exact ⟨a,by omega,hi,h,hn⟩
    exact ⟨i,le_rfl,by omega,z,nx⟩

theorem rll_last (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) (zero : pavC d (t/2)=0) :
    ∃ a l, t/2≤a ∧ a<t ∧ pavC d a=0 ∧ pavC d (a+1)≠0 ∧
      2*a+2+l=m ∧ 1≤l ∧ Rll (fun i => pavC d (a+i)) (fun i => rllS d q m (2*a+2+i)) l := by
  have off := H.offset
  have ou := H.ou
  have line := pav_line bad H tp le_rfl (by omega) zero
  have lt := pav_bound H (by omega : t≤m)
  obtain ⟨a,floor,cap,z,nz⟩ := rll_find (pavC d) (by omega : pavC d t≠0) zero (by omega)
  have deep := qis_room bad H tp floor (by omega) z
  refine ⟨a,m-(2*a+2),floor,cap,z,nz,by omega,by omega,?_⟩
  exact rll_data bad H tp floor (by omega) z nz (by omega)

theorem rll_phase (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) (zero : pavC d (t/2)=0) :
    bayHeight d%60=1 ∧ u%4=1 ∧ t%4=1 ∧ e%4=1 := by
  obtain ⟨a,l,floor,cap,z,_,len,lp,h⟩ := rll_last bad H tp zero
  have ph := pav_phase bad H z (by omega) (by omega)
  have pair := pav_phases bad H tp floor (by omega) z
  have odd : l%4=1 ∨ l%4=3 := ((rll_classify h lp).2).imp And.left And.left
  have off := H.offset
  refine ⟨ph,pair.1,?_⟩
  rcases pair.2 with ok|no
  · exact ok
  have even : t%4=0 := no.1
  have residue : u%4=1 := pair.1
  exfalso
  clear pair
  omega

theorem rll_strong (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (outside : ¬(bayHeight d%60=1 ∧ u%4=1 ∧ t%4=1 ∧ e%4=1)) :
    2^(t/2)*(2^bayWidth d-d)<(2^(t/2+1)-1)*2^(bayWidth d-bayHeight d) := by
  have off := H.offset
  apply pav_upper bad H (by omega)
  exact fun zero => outside (rll_phase bad H tp zero)

#print axioms rll_find
#print axioms rll_last
#print axioms rll_phase
#print axioms rll_strong

end FiveSeedForest
