import DaturaCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem eh_size (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d)
    (size : R=yaSpan e d p) (val : g=e+4-4*bayHeight d) (wide : p^2≤2^v*e) :
    524599≤e ∧ 3≤g ∧ g≤Nat.log 2 e-12 ∧ 4*e≤17*L ∧ 9*R^2<16*e*(2^(v+2)*g) := by
  obtain ⟨big,gp,top,low,cap⟩ := ab_size bad len rfl (Nat.zero_le _) val
  refine ⟨big,gp,top,low,?_⟩
  let A := yaSpan e d 0
  have eq : R=A+2*p := by unfold A;unfold yaSpan at *;omega
  have ne : 1≤2^v := Nat.one_le_pow _ _ (by decide)
  have cross : 9*R^2≤18*A^2+72*p^2 := by
    rw [eq]
    nlinarith only [sq_nonneg ((A:ℤ)-2*(p:ℤ))]
  rw [pow_add]
  change 9*A^2<16*e*g at cap
  nlinarith only [cross,wide,cap,Nat.mul_le_mul_left (e*g) ne,Nat.mul_le_mul_left (2^v*e) gp]

theorem eh_log (g u : ℕ) : Nat.log 2 (2^u*g)≤u+Nat.log 2 g := by
  by_cases z : g=0
  · simp [z]
  have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1<2) g)
    (by positivity : 0<2^u)
  rw [←pow_add] at h
  have := Nat.log_lt_of_lt_pow (by positivity : 2^u*g≠0) h
  omega

theorem eh_many {W C : ℤ} {f : ℕ → ℤ} (bad : PoppyBad e d)
    (len : L=bayWidth d-bayHeight d) (size : R=yaSpan e d p)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (start : |C|≤2^p)
    (coeff : ∀ i<L, |f i|≤2^p)
    (dvd : (2:ℤ)^L∣W*((2^bayWidth d-d:ℕ):ℤ)-xerPartial C f L)
    (room : 14*R≤L) : 1≤(xerSupport L f).card := by
  have reg : XerRoom e d p := by unfold XerRoom;unfold yaSpan at size;omega
  have marks := xer_sparse bad reg len pos odd bound start coeff dvd
  obtain ⟨i,hi,_⟩ := ww_middle marks (by unfold xerSpan;unfold yaSpan at size;omega : xerSpan e d p≤R)
    (by omega)
  exact card_pos.mpr ⟨i,hi⟩

#print axioms eh_size
#print axioms eh_log
#print axioms eh_many

end FiveSeedForest
