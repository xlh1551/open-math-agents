import QuercusRoom

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

theorem quercus_inverse (odd : Odd Q) (op : Odd P)
    (eq : P*q=(Q:ℤ)+α*2^w+β*(2^w)^2)
    (main : (q:ℤ)*d ≡ 1+2^t*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^j]) (room : w≤j) :
    (Q:ℤ)*d ≡ P [ZMOD 2^w] := by
  have md := main.of_dvd (pow_dvd_pow (2:ℤ) room)
  have link := larkspur_expand odd op w 0 eq (by rw [pow_one];exact md)
    (δ:=(2:ℤ)^t) (d:=d)
  simpa only [Nat.zero_add,pow_one,ulmusH,ulmus_zero,mul_one] using link

theorem quercus_ratio (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) h u g m q k)
    (words : ∀ b i : ℕ, (d-1)/2^i%2^b∈S b)
    (rp : 16≤R) (ap : 5≤a) (rt : R<2^a) (large : 16*a+40≤Nat.log 2 e)
    (xv : X.natAbs=2^((u+3)/2)) (time : w=Nat.log 2 e/2) (sc : u=t+2*w)
    (tiny : 2^t≤4*R) (odd : Odd Q) (op : Odd P) (pr : P.natAbs≤R) (qr : 4*Q<R)
    (inv : P*(q+X) ≡ Q [ZMOD 2^(Nat.log 2 e)]) : Quercus S a (Nat.log 2 e) := by
  induction Q using Nat.strong_induction_on generalizing P with
  | h Q ih =>
    by_cases one : Q=1
    · subst Q
      rw [Int.natCast_one] at inv
      have pn : P≠0 := by have := Int.odd_iff.mp op;omega
      exact ((kale_unit H xv pn inv).not_ge (quercus_unit pr rt ap large sc time tiny)).elim
    by_cases cop : Q.Coprime P.natAbs
    · obtain ⟨p,pp,pq⟩ := Nat.exists_prime_and_dvd one
      have pn : ¬(p:ℤ)∣P := by
        intro hit
        have na := Int.natAbs_dvd_natAbs.mpr hit
        rw [Int.natAbs_natCast] at na
        exact pp.not_dvd_one (by rw [←cop.gcd_eq_one];exact Nat.dvd_gcd pq na)
      obtain ⟨α,β,ha,hb,eq⟩ := marigold_shape H pr (by omega : Q≤R) rp time sc xv tiny inv
      have hc := marigold_gamma pr rp tiny
      have room := quercus_width H qr rt time large
      have main := marigold_main H sc
      have fit := (Nat.le_mul_of_pos_left w (show 0<2*Q by have := odd.pos;omega)).trans room
      exact quercus_windows bad (wattle_ivy H.witness.path) words odd op pp pq pn cop rp qr
        pr ha hb hc eq main (quercus_inverse odd op eq main fit) ap rt time room
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (show Q.gcd P.natAbs≠1 from cop)
    have pq := pd.trans (Nat.gcd_dvd_left _ _)
    have pa : (p:ℤ)∣P := Int.natAbs_dvd_natAbs.mp
      (by rw [Int.natAbs_natCast];exact pd.trans (Nat.gcd_dvd_right _ _))
    obtain ⟨b,Y,lt,le,ob,oy,hit⟩ := marigold_reduce odd op pp pq pa inv
    exact ih b lt ob oy (le.trans pr) (by omega) hit

#print axioms quercus_inverse
#print axioms quercus_ratio

end FiveSeedForest
