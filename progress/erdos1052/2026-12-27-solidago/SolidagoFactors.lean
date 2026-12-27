import SolidagoMagnitude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def sldFactors (m A X : ℕ) : Finset ℕ :=
  if 0<X ∧ X<2^(5*m*A) then X.primeFactors.filter (fun p => 2^A≤p) else ∅

theorem sld_mem_factors (ep : e.Prime) (big : 2^A≤e) (dvd : e∣X)
    (pos : 0<X) (lt : X<2^(5*m*A)) : e∈sldFactors m A X := by
  rw [sldFactors,if_pos ⟨pos,lt⟩]
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ep,dvd,pos.ne'⟩,big⟩

theorem sld_factors_card (m A X : ℕ) : (sldFactors m A X).card≤5*m := by
  unfold sldFactors
  split
  · rename_i ok
    let T := X.primeFactors.filter (fun p => 2^A≤p)
    change T.card≤5*m
    by_contra! many
    have sub : T⊆X.primeFactors := filter_subset _ _
    have dv := (Finset.prod_dvd_prod_of_subset T X.primeFactors
      (fun p => p) sub).trans (Nat.prod_primeFactors_dvd X)
    have bound : 2^(5*m*A)≤X := by
      calc
        _ = (2^A)^(5*m) := by rw [mul_comm _ A,pow_mul]
        _ ≤ (2^A)^T.card := Nat.pow_le_pow_right (by positivity) many.le
        _ = ∏ _p ∈ T, 2^A := (prod_const _).symm
        _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun _ hp => (mem_filter.mp hp).2)
        _ ≤ X := Nat.le_of_dvd ok.1 dv
    exact ok.2.not_ge bound
  simp

theorem sld_small_log (ka : K≤A) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (lt : p<2^A) (ml : 3≤m) (mb : m+1≤2^b)
    (gap : r=m*p+g) (gb : g≤A+K) : Nat.log 2 e≤2*A+b-1 := by
  have lim := gb.trans (qsn_gap ka)
  have rt : r<2^(A+b) := by
    rw [gap,pow_add,mul_comm (2^A)]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ mb)
    rw [add_mul,one_mul]
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (by omega : 0<m)) lim
  rw [fac]
  have hi := Nat.mul_lt_mul_of_lt_of_lt lt rt
  rw [←pow_add] at hi
  have := Nat.log_lt_of_lt_pow (Nat.mul_pos pp.pos rp.pos).ne' hi
  omega

#print axioms sld_mem_factors
#print axioms sld_factors_card
#print axioms sld_small_log

end FiveSeedForest
