import FigwortSum

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℤ}

theorem fg_flip {A : ℤ} {f : ℕ → ℤ} (ap : 0≤A) (aw : A≤W)
    (bound : ∀ i<L, |f i|≤W) (card : (xerSupport L f).card≤m)
    (rep : (2:ℤ)^L∣W*x-xerPartial (-A) f L)
    (hi : L≤j) (id : D+x+u=2^j) (unit : u≤1) :
    ∃ C : ℤ, ∃ c : ℕ → ℤ, |C|≤W ∧ (∀ i<L, |c i|≤W) ∧ (xerSupport L c).card≤m ∧
      (2:ℤ)^L∣W*D-xerPartial C c L := by
  refine ⟨A-W*u,fun i => -f i,?_,?_,?_,?_⟩
  · rw [abs_le]
    rcases (by omega : u=0 ∨ u=1) with h|h
    · rw [h,Nat.cast_zero,mul_zero];omega
    rw [h,Nat.cast_one,mul_one];omega
  · intro i h
    rw [abs_neg]
    exact bound i h
  · simpa only [xerSupport,neg_ne_zero] using card
  have eq : (D:ℤ)+x+u=2^j := by exact_mod_cast id
  have pre : xerPartial (A-W*u) (fun i => -f i) L= -xerPartial (-A) f L-W*u := by
    simp only [xerPartial,mul_neg,sum_neg_distrib]
    ring
  rw [pre,show W*D-(-xerPartial (-A) f L-W*u)=W*2^j-(W*x-xerPartial (-A) f L) by
    linear_combination W*eq]
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _) rep

theorem fg_support (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d)
    (wp : 1≤W) (odd : W%2=1) (size : |W|≤2^p) (chain : FgChain x W L m) :
    ∃ r≤m, EhCount e d p r := by
  have hi : d<2^bayWidth d := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨A,f,ap,aw,bound,card,rep⟩ := fg_mod wp chain
  have introD : ∃ C : ℤ, ∃ c : ℕ → ℤ, |C|≤W ∧ (∀ i<L, |c i|≤W) ∧ (xerSupport L c).card≤m ∧
      (2:ℤ)^L∣W*((2^bayWidth d-d:ℕ):ℤ)-xerPartial C c L := by
    rcases which with eq|eq|eq
    · rw [←eq]
      exact ⟨-A,f,by rw [abs_neg,abs_of_nonneg ap];exact aw,bound,card,rep⟩
    · have pos : 1<d := by obtain ⟨n,F,_,free,_⟩ := bad;exact free.1
      exact fg_flip (j:=bayWidth d) (u:=1) ap aw bound card rep (by omega) (by omega) le_rfl
    exact fg_flip (j:=bayWidth d) (u:=0) ap aw bound card rep (by omega) (by omega) (by decide)
  obtain ⟨C,c,start,coeff,few,dvd⟩ := introD
  have ub := (le_abs_self W).trans size
  exact ⟨_,few,eh_support bad len wp odd size (start.trans ub)
    (fun i h => (coeff i h).trans ub) dvd⟩

#print axioms fg_flip
#print axioms fg_support

end FiveSeedForest
