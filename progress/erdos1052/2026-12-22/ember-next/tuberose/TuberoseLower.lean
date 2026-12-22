import TuberoseWindows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem tuberose_lower (bad : PoppyBad e d) (D : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (words : ∀ m i : ℕ, (d-1)/2^i%2^m∈S m)
    (charge : ∀ m, 33^m*(S m).card≤2^23*40^m) (bl : b≤L)
    (split : u=2*w+t) (odd : Odd Q) (op : Odd P)
    (ps : P.natAbs≤2^L) (qs : Q≤2^b) (md : P*q ≡ Q [ZMOD 2^w]) :
    33^b*(w/(g+t+1))≤((13500000+18*(L-b))*2^23)*40^b := by
  induction Q using Nat.strong_induction_on generalizing P with
  | h Q ih =>
    by_cases one : Q=1
    · subst Q
      rw [Int.natCast_one] at md
      have := queenflower_unit D split op ps md
      have cap : w/(g+t+1)<4*L+3 := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0<g+t+1)).mpr
        nlinarith
      exact tuberose_short (Nat.zero_le b) bl (by omega) charge
    by_cases cop : Q.Coprime P.natAbs
    · let a := L+5
      let H := 2*(g+t+1)
      have ap : 5≤a := by unfold a;omega
      have hp : 10≤H := by
        have := Nat.odd_iff.mp D.odd
        have := D.gap
        unfold H
        omega
      obtain ⟨near,area,fit⟩ := spirea_lower bad D.lower rfl D.grade
      obtain ⟨α,ha⟩ := Int.modEq_iff_add_fac.mp md.symm
      have eq : P*q=(Q:ℤ)+α*2^w := by rw [ha];ring
      have grow : 2^L<2^(a-2) := Nat.pow_lt_pow_right (by decide) (by unfold a;omega)
      have small := ps.trans_lt grow
      have size := (qs.trans (Nat.pow_le_pow_right (by decide : 0<2) bl)).trans_lt grow
      have sc := D.scale
      have bound := queenflower_coefficient small eq D.upper size ap (by omega : 2≤H) (by omega : 2*m=2*w+t+g) rfl
      have main := Int.natCast_modEq_iff.mpr D.lower.main.symm
      push_cast at main
      rw [mul_comm (d:ℤ),show u=t+w*2 by omega,pow_add,pow_mul,add_comm _ 1] at main
      have time : w/(g+t+1)=2*w/H := (Nat.mul_div_mul_left _ _ (show 0<2 by decide)).symm
      have := odd.pos
      exact tuberose_windows bad D.legal words charge odd op cop ps (by omega) bl hp time qs bound
        (by unfold H;omega) eq main (fun l cost => starwort_fit D.lower.split near area split rfl cost)
        (by omega)
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (show Q.gcd P.natAbs≠1 from cop)
    have pq := pd.trans (Nat.gcd_dvd_left _ _)
    have pa : (p:ℤ)∣P := Int.natAbs_dvd_natAbs.mp
      (by rw [Int.natAbs_natCast];exact pd.trans (Nat.gcd_dvd_right _ _))
    obtain ⟨b,Y,lt,le,ob,oy,hit⟩ := marigold_reduce odd op pp pq pa md
    exact ih b lt ob oy (le.trans ps) (by omega) hit

#print axioms tuberose_lower

end FiveSeedForest
