import OleanderPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oleander_odd (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (ep : e.Prime) (dvd : F.value∣2^e+1) : Odd e := by
  rcases ep.eq_two_or_odd with rfl|odd
  · have dv : F.value∣5 := dvd
    have big := nettle_value_large F mm least
    have := nettle_value_three F
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp dv with one|five <;> omega
  exact Nat.odd_iff.mpr odd

theorem oleander_height_pow (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime)
    (dvd : F.value∣2^e+1) (wide : e<2*F.width) (se : 2^s≤e) :
    4*F.cost m+s≤e+14 := by
  have odd := oleander_odd F mm least ep dvd
  have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  have ne : ¬3∣F.value := by have := nettle_value_three F;omega
  have proper : F.value<2^e+1 := lt_of_le_of_ne (Nat.le_of_dvd (by positivity) dvd)
    (fun eq => ne (eq.symm ▸ three))
  obtain ⟨f,a,q,H⟩ := nettle_index F mm least dvd proper wide
  by_cases single : ∀p∈F.leaves,p=m
  · obtain ⟨dm,path⟩ := nettle_path F mm single H.big
    rw [←H.df] at three
    have div := (Nat.prime_three.dvd_mul.mp three).resolve_left ne
    have bd := nettle_bound F path dm H.ex H.lt div (by have := H.oq;omega) H.small
    exact nettle_log_single H bd (oleander_linear F path dm H ep odd bd) se
  push Not at single
  obtain ⟨p,pm,diff⟩ := single
  exact nettle_log_multi (nettle_multi F mm least rfl rfl rfl H pm diff) se

theorem oleander_height (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime)
    (dvd : F.value∣2^e+1) (wide : e<2*F.width) :
    4*F.cost m+Nat.log 2 e≤e+14 :=
  oleander_height_pow F mm least ep dvd wide (Nat.pow_log_le_self 2 ep.ne_zero)

#print axioms oleander_odd
#print axioms oleander_height_pow
#print axioms oleander_height

end FiveSeedForest
