import EchinaceaLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem eh_word (bad : PoppyBad e d) (hp : 0<p) (pl : p≤L)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d) (len : L=bayWidth d-bayHeight d) :
    ∃ C : ℤ, ∃ c : ℕ → ℤ, AcWord x L p C c ∧
      (2:ℤ)^L ∣ (2^p-1)*((2^bayWidth d-d:ℕ):ℤ)-xerPartial C c L := by
  have hi : d<2^bayWidth d := Nat.lt_pow_succ_log_self (by decide) _
  rcases which with eq|eq|eq
  · rw [←eq]
    have card : (xerSupport L (acCoeff x p)).card=(xerMismatch x L p).card := by
      rw [ac_support,card_image_of_injective]
      exact fun _ _ h => Nat.add_left_cancel h
    exact ⟨_,_,⟨(ac_bounds x hp).2.2.2.1,fun i _ => ac_coeff _ _ i,card⟩,ac_cong _ pl⟩
  · have pos : 1<d := by obtain ⟨n,F,_,free,_⟩ := bad;exact free.1
    exact ac_value (j:=bayWidth d) (u:=1) hp pl (by omega) (by omega) le_rfl
  exact ac_value (j:=bayWidth d) (u:=0) hp pl (by omega) (by omega) (by decide)

theorem eh_mismatch (bad : PoppyBad e d) (hp : 0<p)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d) (len : L=bayWidth d-bayHeight d) :
    EhCount e d p (xerMismatch x L p).card := by
  have big := (ab_size bad len rfl (Nat.zero_le _) rfl).1
  have size := (ya_length bad len).2
  let q := min p L
  have hq : 0<q := by unfold q;omega
  obtain ⟨C,c,⟨start,coeff,card⟩,dvd⟩ := eh_word bad hq (min_le_right _ _) which len
  obtain ⟨pos,odd,bound,_⟩ := ac_bounds x hq
  have mono := crocus_pow (show q≤p from min_le_left _ _)
  have eq : xerMismatch x L p=xerMismatch x L q := by
    by_cases lo : p≤L
    · rw [show q=p from min_eq_left lo]
    unfold xerMismatch
    rw [show L-p=0 by omega, show L-q=0 by unfold q;omega]
    simp
  rw [eq,←card]
  exact eh_support bad len pos odd (bound.trans mono) (start.trans mono)
    (fun i hi => (coeff i hi).trans mono) dvd

theorem eh_changes (bad : PoppyBad e d) (large : 128≤Nat.log 2 e) (hp : 0<p)
    (small : p^2≤e) (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d)
    (len : L=bayWidth d-bayHeight d) :
    (Nat.log 2 e)^2≤20*Nat.log 2 (Nat.log 2 e)*(xerMismatch x L p).card :=
  (eh_mismatch bad hp which len).2.2 large small

#print axioms eh_word
#print axioms eh_mismatch
#print axioms eh_changes

end FiveSeedForest
