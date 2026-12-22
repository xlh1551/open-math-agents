import ZephyrWitness

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zephyr_survive (eq : 4*h+g=e+4) (hp : h.Prime)
    (hi : 4*D+g<e) (le : e≤N)
    (rough : ∀ p : ℕ, p.Prime → p≤D → ¬p∣e) :
    h-1∈zephyrSurvivors N D g := by
  have := hp.two_le
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  intro p sm pp big _
  rw [Nat.sub_add_cancel (by omega : 1≤h)]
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

theorem zephyr_transfer (hit : ZephyrWitness e g) (big : 256≤D)
    (hi : 4*D+g<e) (large : 256*D^4*g<e) (le : e≤N) :
    e∈(zephyrSurvivors N D g).image (fun x => 4*(x+1)+g-4) := by
  have rough := fun p => zephyr_rough (p:=p) hit big hi large
  obtain ⟨F,m,mm,least,odd,dvd,hp,eq,_⟩ := hit
  have := fern_forest F mm least odd dvd
  have link : 4*F.cost m+g=e+4 := by omega
  exact mem_image.mpr ⟨_,zephyr_survive link hp hi le rough,by have := hp.two_le;omega⟩

#print axioms zephyr_survive
#print axioms zephyr_transfer

end FiveSeedForest
