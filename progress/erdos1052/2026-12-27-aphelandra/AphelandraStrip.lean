import AphelandraBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t a b p q : ℕ} {S : Finset ℕ}

theorem aph_child (eq : 2^t+1=3*q) (split : t=b+2) (ob : Odd b) (dv : a∣b) :
    2^a+1∣3*(q+1) := by
  have id : 3*(q+1)=4*(2^b+1) := by
    rw [split,pow_add] at eq
    norm_num1 at eq
    omega
  rw [id]
  exact dvd_mul_of_dvd_right (aty_lift ob dv) _

-- Use the shifted divisibility directly, so that no assumption t∣ν₂(n) is needed.
theorem aph_strip (D : Data n S) (shifted : q+1∣2*n) (eq : 2^t+1=3*q)
    (split : t=b+2) (ob : Odd b) (dv : a∣b) (res : a%6=5) : 5∣a := by
  have oa := ob.of_dvd_nat dv
  have three : 3∣2^a+1 := by simpa only [one_pow] using oa.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨u,hu⟩ := three
  have child := aph_child eq split ob dv
  rw [hu] at child
  have uq := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) child
  obtain ⟨r,rp,ru,rr⟩ := exists_prime_mod3 u (aty_mod res hu)
  have hit : r∣2^a+1 := by rw [hu];exact dvd_mul_of_dvd_right ru _
  have r2 : r≠2 := by
    rintro rfl
    have := dvd_pow_self 2 (show a≠0 by omega)
    omega
  have rn := to_n rp r2 ((ru.trans uq).trans shifted)
  have rm : r∈S := Classical.byContradiction fun out => bad_residue D rp r2 rr out rn
  have idx := index_order oa hit
  have alt : r=11 ∨ r=17 ∨ r=41 ∨ r=53 := by
    rcases D.shape with h|h <;> rw [h] at rm <;> simp only [mem_insert,mem_singleton] at rm <;> omega
  rcases alt with rfl|rfl|rfl|rfl
  · rwa [order_11] at idx
  all_goals first | rw [order_17] at idx | rw [order_41] at idx | rw [order_53] at idx
  all_goals omega

theorem aph_forbid (D : Data n S) (shifted : q+1∣2*n) (eq : 2^t+1=3*q)
    (split : t=b+2) (ob : Odd b) : ¬25∣b ∧ ¬35∣b := by
  constructor
  · intro dv
    have hit := dvd_trans (by decide : 251∣2^25+1) (aph_child eq split ob dv)
    have part := (by decide : Nat.Coprime 251 3).dvd_of_dvd_mul_left hit
    have pp : Nat.Prime 251 := by decide
    have out : 251∉S := by rcases D.shape with e|e <;> rw [e] <;> simp
    exact bad_residue D pp (by decide) (by decide) out (to_n pp (by decide) (part.trans shifted))
  intro dv
  have hit := dvd_trans (by decide : 281∣2^35+1) (aph_child eq split ob dv)
  have part := (by decide : Nat.Coprime 281 3).dvd_of_dvd_mul_left hit
  have pp : Nat.Prime 281 := by decide
  have out : 281∉S := by rcases D.shape with e|e <;> rw [e] <;> simp
  exact bad_residue D pp (by decide) (by decide) out (to_n pp (by decide) (part.trans shifted))

theorem aph_split (D : Data n S) (shifted : q+1∣2*n) (eq : 2^t+1=3*q)
    (big : 13≤t) (res : t%6=1) :
    ∃ f : ℕ,t=5*f+2 ∧ 3≤f ∧ f%6=1 ∧ ¬5∣f ∧ ¬7∣f ∧ ∀ a : ℕ,a∣f → a%6=1 := by
  let b := t-2
  have split : t=b+2 := by unfold b;omega
  have br : b%6=5 := by omega
  have ob : Odd b := Nat.odd_iff.mpr (by omega)
  have five := aph_strip D shifted eq split ob (dvd_refl b) br
  obtain ⟨sq,sev⟩ := aph_forbid D shifted eq split ob
  obtain ⟨f,hf⟩ := five
  have fr : f%6=1 := by omega
  have no : ¬5∣f := by omega
  refine ⟨f,by omega,by omega,fr,no,by omega,?_⟩
  intro a dv
  have odd : ¬2∣a := fun d => (show ¬2∣f by omega) (d.trans dv)
  have three : ¬3∣a := fun d => (show ¬3∣f by omega) (d.trans dv)
  by_contra bad
  have ab : a∣b := dv.trans (by rw [hf];exact dvd_mul_left _ _)
  exact no ((aph_strip D shifted eq split ob ab (by omega)).trans dv)

#print axioms aph_child
#print axioms aph_strip
#print axioms aph_forbid
#print axioms aph_split

end FiveSeedForest
