import IvyGrammar

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

def ivyBase : ℕ → Finset ℕ
  | 0 => range (2^0)
  | 1 => range (2^1)
  | 2 => range (2^2)
  | 3 => range (2^3)
  | m+4 => ((ivyBase (m+3)).image fun z => 2*z) ∪ ((ivyBase m).image fun z => 16*z+15)

def ivyWords (m : ℕ) := (ivyBase (m+3)).image fun w => w/8

theorem ivy_zero (m : ℕ) : 0∈ivyBase m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m<4
    · interval_cases m <;> simp [ivyBase]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤m)
    rw [ivyBase]
    exact mem_union_left _ (mem_image.mpr ⟨0,ih _ (by omega : m+3<m+4),by simp⟩)

theorem ivy_base (legal : Ivy z) (m : ℕ) : z%2^m∈ivyBase m := by
  induction legal generalizing m with
  | zero => rw [Nat.zero_mod];exact ivy_zero m
  | @even x h ih =>
    by_cases small : m<4
    · interval_cases m <;> rw [ivyBase] <;> exact mem_range.mpr (Nat.mod_lt _ (by decide))
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤m)
    rw [ivyBase]
    refine mem_union_left _ (mem_image.mpr ⟨_,ih (m+3),?_⟩)
    rw [show m+4=1+(m+3) by omega,pow_add (2:ℕ) 1,pow_one,Nat.mod_mul,
      show 2*x%2=0 by omega,show 2*x/2=x by omega,zero_add]
  | @ones x h ih =>
    by_cases small : m<4
    · interval_cases m <;> rw [ivyBase] <;> exact mem_range.mpr (Nat.mod_lt _ (by decide))
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤m)
    rw [ivyBase]
    refine mem_union_right _ (mem_image.mpr ⟨_,ih m,?_⟩)
    rw [show m+4=4+m by omega,pow_add,show (2:ℕ)^4=16 by decide,Nat.mod_mul,
      show (16*x+15)%16=15 by omega,show (16*x+15)/16=x by omega,add_comm]

theorem ivy_words (legal : Ivy z) (m i : ℕ) : z/2^i%2^m∈ivyWords m := by
  obtain ⟨w,ok,link⟩ := ivy_pad legal i
  refine mem_image.mpr ⟨_,ivy_base ok (m+3),?_⟩
  have := Nat.mod_lt w (by decide : 0<8)
  rw [←link,show m+3=3+m by omega,pow_add,show (2:ℕ)^3=8 by decide,Nat.mod_mul]
  omega

theorem ivy_block (legal : Ivy (f-1)) (odd : Odd f) (m : ℕ) (pos : 0< i) :
    f/2^i%2^m∈ivyWords m := by
  have eq : f/2^i=(f-1)/2^i := by
    have := Nat.odd_iff.mp odd
    rw [show i=1+(i-1) by omega,pow_add,pow_one,←Nat.div_div_eq_div_mul,
      ←Nat.div_div_eq_div_mul,show f/2=(f-1)/2 by omega]
  rw [eq]
  exact ivy_words legal m i

#print axioms ivy_zero
#print axioms ivy_base
#print axioms ivy_words
#print axioms ivy_block

end FiveSeedForest
