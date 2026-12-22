import EchinaceaCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem eh_lower (gcap : g≤s-12) (large : 128≤s)
    (log : s≤15+Nat.log 2 g+4*ehRoot s r) :
    s^2≤20*Nat.log 2 s*r := by
  let t := Nat.log 2 s
  let A := ehRoot s r
  have sqr : A^2≤(abSlots s+2)*r := by
    simpa only [A,ehRoot,sq] using Nat.sqrt_le ((abSlots s+2)*r)
  have low : 7≤t := Nat.le_log_of_pow_le (by decide) large
  have gg : Nat.log 2 g≤t := Nat.log_mono_right (by omega : g≤s)
  change s≤15+Nat.log 2 g+4*A at log
  change s^2≤20*t*r
  by_cases eq : t=7
  · have slots : abSlots s+2=6 := by unfold abSlots;change t/2+1+2=6;omega
    rw [slots] at sqr
    have frac := Nat.pow_le_pow_left (show 106*s≤512*A by omega) 2
    rw [eq]
    nlinarith only [frac,sqr,Nat.zero_le r]
  have step : ∀ n : ℕ, 8≤n → 10*(15+n)≤2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ];omega
  have up : 10*(15+t)≤s := (step t (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
  have frac := Nat.pow_le_pow_left (show 9*s≤40*A by omega) 2
  have factor : 8*(abSlots s+2)≤7*t := (ab_compare rfl large).1
  nlinarith only [frac,sqr,Nat.mul_le_mul_right r factor,Nat.zero_le (t*r)]

def EhCount (e d p r : ℕ) : Prop :=
  let s := Nat.log 2 e
  let g := e+4-4*bayHeight d
  (p≤s → s≤13+Nat.log 2 g+4*ehRoot s r) ∧
  (∀ v : ℕ, p^2≤2^v*e → s≤15+v+Nat.log 2 g+4*ehRoot s r) ∧
  (128≤s → p^2≤e → s^2≤20*Nat.log 2 s*r)

theorem eh_support {W C : ℤ} {f : ℕ → ℤ} (bad : PoppyBad e d)
    (len : L=bayWidth d-bayHeight d)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (start : |C|≤2^p)
    (coeff : ∀ i<L, |f i|≤2^p)
    (dvd : (2:ℤ)^L∣W*((2^bayWidth d-d:ℕ):ℤ)-xerPartial C f L) :
    EhCount e d p (xerSupport L f).card := by
  let g := e+4-4*bayHeight d
  let s := Nat.log 2 e
  let r := (xerSupport L f).card
  have step : ∀ {u : ℕ}, 524599≤e → 4*e≤17*L → 9*(yaSpan e d p)^2<16*e*(2^u*g) →
      s≤13+u+Nat.log 2 g+4*ehRoot s r := fun {_} =>
    eh_count (g:=g) bad len pos odd bound start coeff dvd rfl
  have gen : ∀ v : ℕ, p^2≤2^v*e → s≤15+v+Nat.log 2 g+4*ehRoot s r := by
    intro v hv
    obtain ⟨big,_,_,wide,cap⟩ := eh_size bad len rfl (rfl : g=e+4-4*bayHeight d) hv
    rw [show 15+v=13+(v+2) by omega]
    exact step big wide cap
  refine ⟨fun low => ?_,gen,fun large hp => ?_⟩
  · obtain ⟨big,_,_,wide,cap⟩ := ab_size bad len rfl low (rfl : g=e+4-4*bayHeight d)
    exact step (u:=0) big wide (by simpa only [pow_zero,one_mul] using cap)
  have top := (ab_size bad len rfl (Nat.zero_le _) (rfl : g=e+4-4*bayHeight d)).2.2.1
  exact eh_lower top large (gen 0 (by simpa using hp))

#print axioms eh_lower
#print axioms eh_support

end FiveSeedForest
