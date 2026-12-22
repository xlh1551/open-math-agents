import VervainHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def VervainHigh (e d : ℕ) : Prop :=
  Odd e ∧ d∣2^e+1 ∧ ∃ (F : NettleForest) (m : ℕ), F.value=d ∧ m∈F.nodes ∧
    (∀p∈F.nodes,m≤p) ∧ 128*(e+4-4*F.cost m)≤e

theorem vervain_product (one : VervainHigh e d) (two : VervainHigh e f) :
    ¬d*f∣2^e+1 := by
  obtain ⟨oe,dv,F,m,rfl,mm,least,sm⟩ := one
  obtain ⟨_,dt,H,r,rfl,rr,least',sm'⟩ := two
  obtain ⟨base,w,h,a,b,_⟩ := vervain_high F mm least oe dv sm
  obtain ⟨_,w',h',a',b',_⟩ := vervain_high H rr least' oe dt sm'
  exact quill_obstruction (by omega) (by omega) a a'
    (quill_deficit b (by omega)) (quill_deficit b' (by omega))

theorem vervain_unique (one : VervainHigh e d) (two : VervainHigh e f)
    (dp : d.Prime) (fp : f.Prime) : d=f := by
  by_contra ne
  exact vervain_product one two (((Nat.coprime_primes dp fp).mpr ne).mul_dvd_of_dvd_of_dvd
    one.2.1 two.2.1)

theorem vervain_simple (one : VervainHigh e d) : ¬d^2∣2^e+1 := by
  rw [pow_two]
  exact vervain_product one one

/-- All odd-exponent logarithmic failures with prime labels. -/
def VervainBad (e d : ℕ) : Prop :=
  Odd e ∧ d∣2^e+1 ∧ ∃ (F : NettleForest) (m : ℕ), F.value=d ∧ m∈F.nodes ∧
    (∀p∈F.nodes,m≤p) ∧ (∀p∈F.nodes,Nat.Prime p) ∧ e+15<4*F.cost m+Nat.log 2 e

theorem vervain_prime (bad : VervainBad e d) : VervainHigh e d ∧ d.Prime ∧ 1<e := by
  obtain ⟨odd,dv,F,m,rfl,mm,least,prime,fail⟩ := bad
  have sm := vervain_log_high F mm least odd dv fail
  obtain ⟨big,_,_,_,_,mem⟩ := vervain_high F mm least odd dv sm
  exact ⟨⟨odd,dv,F,m,rfl,mm,least,sm⟩,prime _ mem,by omega⟩

#print axioms vervain_product
#print axioms vervain_unique
#print axioms vervain_simple
#print axioms vervain_prime

end FiveSeedForest
