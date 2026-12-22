import QueenflowerCoefficient

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem queenflower_charge (bad : PoppyBad e d) (legal : Ivy (d-1))
    (words : ∀ m i : ℕ, (d-1)/2^i%2^m∈S m)
    (odd : Odd Q) (op : Odd P) (cop : Q.Coprime P.natAbs)
    (ps : P.natAbs<2^(a-2)) (big : 1<Q)
    (ap : 5≤a) (hp : 2≤H) (time : s=2*w/H)
    (size : Q<2^(a-2)) (ha : α.natAbs≤2^(a*H-1)) (ht : t<H)
    (eq : P*q=(Q:ℤ)+α*2^w)
    (main : (q:ℤ)*d ≡ 1+2^t*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^j])
    (lp : 0<l) (base : Q∣2^l-1) (lq : l≤Q) (room : 2*l*w≤j)
    (ls : l≤(S (a-2)).card) : Quercus S a s := by
  let R := 2^(a*H-1)
  have le : a+H≤a*H := by nlinarith
  have rp : 4≤R := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤a*H-1)
  have qr : 2*Q≤R := by
    apply (Nat.mul_le_mul_left 2 size.le).trans
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have rt : R<2^(a*H) := Nat.pow_lt_pow_right (by decide) (by omega)
  have pr : P.natAbs≤R := ps.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ht' : (P^2*2^t).natAbs≤R^4 := by
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,show (2:ℤ).natAbs=2 by decide]
    have small : 2^t≤R^2 := by
      unfold R
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left pr 2) small).trans
    rw [←pow_add]
  have ha' : α.natAbs≤R^2 := ha.trans (by rw [pow_two];exact Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨p,pp,pq⟩ := Nat.exists_prime_and_dvd big.ne'
  have pn : ¬(p:ℤ)∣P := by
    intro hit
    have na := Int.natAbs_dvd_natAbs.mpr hit
    rw [Int.natAbs_natCast] at na
    exact pp.not_dvd_one (by rw [←cop.gcd_eq_one];exact Nat.dvd_gcd pq na)
  obtain ⟨n,D,G,T,ξ,_,nt,_,div,period,co,sz,md⟩ := osmanthus_expansion (β:=0)
    odd op pp pq pn rp qr pr ha' (by simp) ht' (by simpa only [zero_mul,add_zero] using eq)
    main lp base lq room rt
  obtain ⟨tm,ma⟩ := quercus_log ap size lp lq nt div
  have win := primrose_limit bad legal period co md sz tm (words _)
  have cost := quercus_charge (a:=a*H) (s:=2*w) (by omega) lp nt (by omega) (by omega) win
  exact ⟨l,_,lp,ls,le_rfl,starwort_divide hp time cost⟩

#print axioms queenflower_charge

end FiveSeedForest
