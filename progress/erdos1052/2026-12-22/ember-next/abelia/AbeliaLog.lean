import AbeliaSlots

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def AbCount (e d r : ℕ) : Prop :=
  let s := Nat.log 2 e
  let g := e+4-4*bayHeight d
  s≤11+Nat.log 2 g+4*Nat.sqrt (2*(abSlots s+2)*r) ∧
    (128≤s → s^2≤40*Nat.log 2 s*r)

theorem ab_count (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d)
    (size : R=yaSpan e d p) (low : p≤Nat.log 2 e) (many : 10≤r)
    (steps : ∀ k : ℕ, 28*R*4^k≤L → 7*((k+3)/2)≤4^(abSlots (Nat.log 2 e)) →
      (k+2)^2≤2*(abSlots (Nat.log 2 e)+2)*r) : AbCount e d r := by
  let s := Nat.log 2 e
  let g := e+4-4*bayHeight d
  let M := 2*(abSlots s+2)*r
  let A := Nat.sqrt M
  obtain ⟨big,_,gcap,wide,cap⟩ := ab_size bad len size low (rfl : g=e+4-4*bayHeight d)
  have sl : 19≤s := Nat.le_log_of_pow_le (by decide) (by omega)
  have hi : M<(A+1)^2 := by simpa only [sq,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt M
  have lo : A^2≤M := by simpa only [sq] using Nat.sqrt_le M
  have ap : 0<A := by
    have minM : 2*r≤M := Nat.mul_le_mul_right r (by omega : 2≤2*(abSlots s+2))
    by_contra! no
    rw [show A=0 by omega] at hi
    norm_num at hi
    omega
  have log : s≤11+Nat.log 2 g+4*A := by
    by_contra! no
    have fit := ab_slots rfl sl (by omega : 11+4*A<s) (by omega : A-1+1=A)
    have small : L<7*R*4^A := by
      by_contra! noRoom
      have h : 28*R*4^(A-1)≤L := by
        have eq : 4^A=4^(A-1)*4 := by rw [←pow_succ,show A-1+1=A by omega]
        rw [eq] at noRoom
        nlinarith only [noRoom]
      have le := steps _ h fit
      rw [show A-1+2=A+1 by omega] at le
      exact (not_lt_of_ge le) hi
    exact (not_lt_of_ge (ab_log big wide cap small (by decide : 17^2*7^2<9*2^11))) no
  refine ⟨log,fun large => ?_⟩
  exact ab_lower gcap large (by omega : s≤13+Nat.log 2 g+4*A) (b:=2) lo

theorem ab_support {W C : ℤ} {c : ℕ → ℤ} (bad : PoppyBad e d)
    (len : L=bayWidth d-bayHeight d) (low : p≤Nat.log 2 e)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (start : |C|≤2^p)
    (coeff : ∀ i<L, |c i|≤2^p)
    (dvd : (2:ℤ)^L∣W*((2^bayWidth d-d:ℕ):ℤ)-xerPartial C c L) :
    AbCount e d (xerSupport L c).card := by
  subst L
  have old := ((xer_support_count bad pos odd bound start coeff dvd).2 low).2
  refine ab_count bad rfl rfl low old ?_
  intro k stop fit
  exact (zt_support bad rfl pos odd bound start coeff dvd rfl stop (.inl fit)).trans
    (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))

#print axioms ab_count
#print axioms ab_support

end FiveSeedForest
