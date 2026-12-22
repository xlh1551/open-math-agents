import StarwortCharge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem starwort_windows (bad : PoppyBad e d) (legal : Ivy (d-1))
    (words : ∀ m i : ℕ, (d-1)/2^i%2^m∈S m)
    (odd : Odd Q) (op : Odd P) (pu : P.natAbs=1) (big : 1<Q)
    (ap : 5≤a) (hp : 2≤H) (time : s=2*w/H)
    (size : Q<2^(a-2)) (ha : α.natAbs≤2^(a*H-1)) (ht : t<H)
    (eq : P*q=(Q:ℤ)+α*2^w)
    (main : (q:ℤ)*d ≡ 1+2^t*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^j])
    (room : ∀ l, H*l≤w → 2*l*w≤j) (wj : w≤j) : Quercus S a s := by
  have pay := starwort_time time
  have le := Nat.le_mul_of_pos_left (s/2) (show 0<H by omega)
  by_cases small : s/2<a+(S (a-2)).card+(a-2)
  · exact quercus_short words ap rfl small
  have inv := quercus_inverse (β:=0) odd op
    (by simpa only [zero_mul,add_zero] using eq) main wj
  have cop : Q.Coprime P.natAbs := by rw [pu];simp
  obtain ⟨l,lp,base,lq,ls⟩ := primrose_initial odd big (quill_facts bad).1.pos cop inv
    (by rw [pu];exact one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega : a≠0))
    size.le (words (a-2)) (by omega)
  have fit := room l ((Nat.mul_le_mul_left H (by omega : l≤s/2)).trans pay)
  exact starwort_charge bad legal words odd op pu big ap hp time size ha ht eq main lp base lq fit ls

#print axioms starwort_windows

end FiveSeedForest
