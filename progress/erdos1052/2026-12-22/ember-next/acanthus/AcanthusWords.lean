import AcanthusShift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def AcWord (x L p : ℕ) (C : ℤ) (c : ℕ → ℤ) : Prop :=
  |C|≤2^p ∧ (∀ i<L, |c i|≤2^p) ∧ (xerSupport L c).card=(xerMismatch x L p).card

theorem ac_value (hp : 0<p) (pl : p≤L) (hi : L≤j) (id : D+x+u=2^j)
    (unit : u≤1) :
    ∃ C : ℤ, ∃ c : ℕ → ℤ, AcWord x L p C c ∧
      (2:ℤ)^L ∣ (2^p-1)*D-xerPartial C c L := by
  let c := fun i => -acCoeff x p i
  let W := (2:ℤ)^p-1
  let C := acInitial x p-W*u
  obtain ⟨_,_,_,_,a,b⟩ := ac_bounds x hp
  have cap : |C|≤2^p := by
    rcases (by omega : u=0 ∨ u=1) with h|h
    · simpa [C,h] using a
    simpa [C,W,h] using b
  have support : xerSupport L c=xerSupport L (acCoeff x p) := by
    ext i
    simp [xerSupport,c]
  have card : (xerSupport L c).card=(xerMismatch x L p).card := by
    rw [support,ac_support,card_image_of_injective]
    exact fun _ _ h => Nat.add_left_cancel h
  refine ⟨C,c,⟨cap,fun i _ => by simpa [c] using ac_coeff x p i,card⟩,?_⟩
  have eq : (D:ℤ)+x+u=2^j := by exact_mod_cast id
  have pre : xerPartial C c L= -xerPartial (-acInitial x p) (acCoeff x p) L-W*u := by
    simp only [C,c,xerPartial,mul_neg,sum_neg_distrib]
    ring
  have step : ((2:ℤ)^p-1)*D-xerPartial C c L =
      W*2^j-((2^p-1)*x-xerPartial (-acInitial x p) (acCoeff x p) L) := by
    rw [pre]
    unfold W
    linear_combination (2^p-1)*eq
  rw [step]
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _) (ac_cong _ pl)

theorem ac_word (bad : PoppyBad e d) (hp : 0<p) (low : p≤Nat.log 2 e)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d) (len : L=bayWidth d-bayHeight d) :
    ∃ C : ℤ, ∃ c : ℕ → ℤ, AcWord x L p C c ∧
      (2:ℤ)^L ∣ (2^p-1)*((2^bayWidth d-d:ℕ):ℤ)-xerPartial C c L := by
  have hi : d<2^bayWidth d := Nat.lt_pow_succ_log_self (by decide) _
  have big := (ab_size bad len rfl low rfl).1
  have lg := crocus_log_le big
  have size := (ya_length bad len).2
  have pl : p≤L := by omega
  rcases which with eq|eq|eq
  · rw [←eq]
    have card : (xerSupport L (acCoeff x p)).card=(xerMismatch x L p).card := by
      rw [ac_support,card_image_of_injective]
      exact fun _ _ h => Nat.add_left_cancel h
    exact ⟨_,_,⟨(ac_bounds x hp).2.2.2.1,fun i _ => ac_coeff _ _ i,card⟩,ac_cong _ pl⟩
  · have pos : 1<d := by obtain ⟨n,F,_,free,_⟩ := bad;exact free.1
    exact ac_value (j:=bayWidth d) (u:=1) hp pl (by omega) (by omega) le_rfl
  exact ac_value (j:=bayWidth d) (u:=0) hp pl (by omega) (by omega) (by decide)

theorem ac_mismatch (bad : PoppyBad e d) (hp : 0<p) (low : p≤Nat.log 2 e)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d) (len : L=bayWidth d-bayHeight d) :
    AbCount e d (xerMismatch x L p).card := by
  obtain ⟨C,c,⟨start,coeff,card⟩,dvd⟩ := ac_word bad hp low which len
  obtain ⟨pos,odd,bound,_⟩ := ac_bounds x hp
  rw [←card]
  exact ab_support bad len low pos odd bound start coeff dvd

theorem ac_changes (bad : PoppyBad e d) (large : 128≤Nat.log 2 e)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d) (len : L=bayWidth d-bayHeight d) :
    (Nat.log 2 e)^2≤40*Nat.log 2 (Nat.log 2 e)*(xerMismatch x L 1).card :=
  (ac_mismatch bad (by decide : 0<1) (by omega) which len).2 large

#print axioms ac_value
#print axioms ac_word

#print axioms ac_mismatch
#print axioms ac_changes

end FiveSeedForest
