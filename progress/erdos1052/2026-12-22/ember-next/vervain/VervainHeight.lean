import VervainUniform

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vervain_close (small : 128*G≤e) (sq : u^2<2*e*G) :
    8*u<e := by
  have h : (8*u)^2<e^2 := by
    rw [mul_pow]
    calc
      _ < 8^2*(2*e*G) := Nat.mul_lt_mul_of_pos_left sq (by decide)
      _ = e*(128*G) := by ring
      _ ≤ e*e := Nat.mul_le_mul_left _ small
      _ = _ := by ring
  by_contra! no
  exact h.not_ge (Nat.pow_le_pow_left no 2)

theorem vervain_high (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (small : 128*(e+4-4*F.cost m)≤e) :
    384≤e ∧ 7*e<16*F.width ∧ 127*e+512≤512*F.cost m ∧
    F.value≤2^F.width ∧ (2^F.width-F.value)*2^F.cost m≤2*2^F.width ∧
    F.value∈F.nodes := by
  have ht := fern_forest F mm least odd dvd
  have close := vervain_close small (vervain_width F mm least odd dvd)
  unfold elmDistance at close
  have single : ∀p∈F.leaves,p=m := by
    intro p pm
    by_contra ne
    rcases le_or_gt (2*F.width) e with lo|hi
    · have := (peony_multiple F mm least dvd lo pm ne).2
      omega
    have proper : F.value<2^e+1 := by
      have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
      have := nettle_value_three F
      have := Nat.le_of_dvd (Nat.succ_pos _) dvd
      omega
    have := nettle_multiple_height F mm least dvd proper hi pm ne
    omega
  have low := (nettle_interval F mm least rfl rfl rfl).2.2.1
  have pos : 0<2^(F.width-F.cost m) := by positivity
  exact ⟨by omega,by omega,by omega,by omega,sage_single F mm least single,
    (nettle_path F mm single (nettle_value_large F mm least)).1⟩

theorem vervain_log_growth (hs : 15≤s) : 128*s≤2^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [pow_succ];omega

theorem vervain_log_high (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (bad : e+15<4*F.cost m+Nat.log 2 e) : 128*(e+4-4*F.cost m)≤e := by
  have ht := fern_forest F mm least odd dvd
  have := Nat.odd_iff.mp odd
  have high := (vervain_log_growth (show 15≤Nat.log 2 e by omega)).trans
    (Nat.pow_log_le_self 2 (by omega))
  omega

#print axioms vervain_close
#print axioms vervain_high
#print axioms vervain_log_growth
#print axioms vervain_log_high

end FiveSeedForest
