import AsterData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aster_survive (eq : 4*h+g=e+4) (hp : h.Prime)
    (hi : 4*X+g<e) (ix : i<L) (shape : h=(i+1)*12+u)
    (rough : ∀ p : ℕ, p.Prime → p≤X → ¬p∣e) :
    i∈asterSurvivors L X g u := by
  refine mem_filter.mpr ⟨mem_range.mpr ix,?_⟩
  intro p sm pp big _
  rw [←shape]
  constructor
  · intro bad
    have dvd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero bad : p∣h)
    have := pp.two_le
    omega
  intro bad
  rw [mul_comm h,eq] at bad
  have md : e+4 ≡ 0+4 [MOD p] := by
    unfold Nat.ModEq
    rw [zero_add,Nat.mod_eq_of_lt big]
    exact bad
  exact rough p pp sm (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 4 md))

noncomputable def asterSlice (E N M g : ℕ) : Finset ℕ :=
  (Ico E (E+N)).filter fun e => M≤e ∧ AsterAt e g

theorem aster_transfer (big : 225≤X) (high : 252≤t) (cap : t^2*(9*X^4*t) ≤ 2^t)
    (E N g : ℕ) :
    ∃ u, (asterSlice E N (9*X^4*t) g).card ≤ (asterSurvivors (N/48+1) X g u).card := by
  let S := asterSlice E N (9*X^4*t) g
  by_cases ne : S.Nonempty
  · let f := S.min' ne
    obtain ⟨mem,lo,hit⟩ := mem_filter.mp (show f ∈ S from min'_mem _ _)
    have base := (mem_Ico.mp mem).1
    obtain ⟨_,_,_,_,_,h,_,eq⟩ := aster_gap hit
    have lim := aster_large hit big high lo
    refine ⟨h-12,?_⟩
    apply card_le_card_of_injOn (fun e => (e-f)/48)
    · intro e he
      have le : f≤e := min'_le S _ he
      obtain ⟨mem',lo',hit'⟩ := mem_filter.mp he
      have top := (mem_Ico.mp mem').2
      obtain ⟨_,_,_,_,_,y,yp,link⟩ := aster_gap hit'
      have split := aster_step hit' hit le
      have deep := aster_large hit' big high lo'
      obtain ⟨d,bad,_⟩ := hit'
      change (e-f)/48 ∈ asterSurvivors _ _ _ _
      exact aster_survive link yp deep (by omega) (by omega)
        (fun p => aster_rough bad big high cap lo')
    intro e he y hy same
    have se := aster_step (mem_filter.mp he).2.2 hit (min'_le S _ he)
    have sy := aster_step (mem_filter.mp hy).2.2 hit (min'_le S _ hy)
    change (e-f)/48=(y-f)/48 at same
    omega
  have zero : S = ∅ := not_nonempty_iff_eq_empty.mp ne
  exact ⟨0,by change S.card ≤ _; rw [zero,card_empty]; omega⟩

#print axioms aster_survive
#print axioms aster_transfer

end FiveSeedForest
