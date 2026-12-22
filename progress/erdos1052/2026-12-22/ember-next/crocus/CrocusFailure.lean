import CrocusSide

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem crocus_log_le (big : 524599≤e) : 16384*Nat.log 2 e≤e := by
  have hi : 19≤Nat.log 2 e := Nat.le_log_of_pow_le (by decide) (by omega)
  have exp : ∀ s : ℕ, 19≤s → 16384*s≤2^s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ];omega
  exact (exp _ hi).trans (Nat.pow_log_le_self _ (by omega))

theorem crocus_failure {W T : ℤ} (bad : PoppyBad e d)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (tiny : |T|≤2^(a+p))
    (stop : a+v≤bayWidth d-bayHeight d)
    (dvd : (2:ℤ)^(a+v) ∣ W*((2^bayWidth d-d:ℕ):ℤ)-T) :
    5*v≤bayWidth d-bayHeight d+6*(elmDistance e (2*bayWidth d)+Nat.log 2 e+2*p+6)+2 ∧
    125*v<7*e+300*p := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  have big : 524599≤E := by
    by_contra! small
    exact (Nat.not_le.mpr fail) (jasmine_pointwise D free small)
  have lg := crocus_log_le big
  obtain ⟨_,_,_,_,late,_⟩ := (iris_candidate D free).resolve_left (Nat.not_le.mpr fail)
  obtain ⟨q,C,m,side,_,_,ou,scale,sm⟩ := dill_data D free fail
  obtain ⟨l,base⟩ := crocus_cast side rfl (by omega) fail sm scale
  have cap := crocus_signed base pos odd bound tiny stop dvd
  have lim := late (show 524288≤E by omega)
  refine ⟨cap,?_⟩
  unfold elmDistance at lim cap
  unfold E at big lg
  omega

#print axioms crocus_log_le
#print axioms crocus_failure

end FiveSeedForest
