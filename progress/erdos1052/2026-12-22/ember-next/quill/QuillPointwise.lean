import QuillObstruction

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem quill_facts (bad : PoppyBad e d) :
    d.Prime ∧ d∣2^e+1 ∧ 65536≤e ∧ 146*elmDistance e (2*bayWidth d)<e ∧
      e+15<4*bayHeight d+Nat.log 2 e ∧ (2^bayWidth d-d)*2^bayHeight d≤2*2^bayWidth d := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have no := Nat.not_le_of_gt fail
  obtain ⟨large,width,_⟩ := (iris_candidate D free).resolve_left no
  exact ⟨((camellia_residue D free).resolve_left no).1,free.2.1,
    large,width,fail,lantana_near D free fail⟩

theorem quill_no_product (one : PoppyBad e d) (two : PoppyBad e f) :
    ¬d*f∣2^e+1 := by
  obtain ⟨_,_,large,w,fail,near⟩ := quill_facts one
  obtain ⟨_,_,_,w',fail',near'⟩ := quill_facts two
  have growth := (nerine_growth (show 361≤e by omega)).2
  unfold elmDistance at w w'
  have da : d<2^bayWidth d := Nat.lt_pow_succ_log_self (by decide) _
  have fb : f<2^bayWidth f := Nat.lt_pow_succ_log_self (by decide) _
  exact quill_obstruction (by omega) (by omega) da.le fb.le
    (quill_deficit near (by omega)) (quill_deficit near' (by omega))

theorem quill_simple (bad : PoppyBad e d) : ¬d^2∣2^e+1 := by
  rw [pow_two]
  exact quill_no_product bad bad

theorem quill_unique (one : PoppyBad e d) (two : PoppyBad e f) : d=f := by
  by_contra ne
  obtain ⟨dp,dv,_⟩ := quill_facts one
  obtain ⟨fp,fv,_⟩ := quill_facts two
  exact quill_no_product one two (((Nat.coprime_primes dp fp).mpr ne).mul_dvd_of_dvd_of_dvd dv fv)

theorem quill_projection (N a b : ℕ) :
    (poppyExponents N a b).card=(poppyPairs N a b).card := by
  apply Finset.card_image_of_injOn
  rintro ⟨e,d⟩ he ⟨e',f⟩ hf eq
  change e=e' at eq
  subst e'
  exact Prod.ext rfl (quill_unique (poppy_mem.mp he).2.1 (poppy_mem.mp hf).2.1)

#print axioms quill_facts
#print axioms quill_no_product
#print axioms quill_simple
#print axioms quill_unique
#print axioms quill_projection

end FiveSeedForest
