import VioletBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def VioletForced (p : ℕ) : Prop :=
  (p%5=2 ∧ p%8=7) ∨ (p%5=3 ∧ (p%8=5 ∨ p%8=7))

theorem violet_step (link : p+1=2^v*x) (p3 : p%3=1) (p5 : p%5≠0) (x3 : x%3=1)
    (child : (x%5=1 ∧ Ivy (x-1)) ∨ VioletForced x) :
    (p%5=1 ∧ Ivy (p-1)) ∨ VioletForced p := by
  have odd : v%2=1 := by
    rcases Nat.even_or_odd v with ⟨i,hi⟩|o
    · have hit : (2:ℕ)^v ≡ 1 [MOD 3] := by
        rw [hi,←two_mul,pow_mul]
        simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow i
      have z := hit.mul_right x
      rw [←link,one_mul] at z
      change (p+1)%3=x%3 at z
      omega
    exact Nat.odd_iff.mp o
  have loop : 2^v ≡ 2^(v%4) [MOD 5] := by
    calc
      _ = 2^(v%4+4*(v/4)) := by rw [Nat.mod_add_div]
      _ ≡ 2^(v%4) [MOD 5] := by
        rw [pow_add,pow_mul]
        simpa using (((by decide : (2:ℕ)^4 ≡ 1 [MOD 5]).pow (v/4)).mul_left (2^(v%4)))
  have mod5 : (p+1)%5=(2^(v%4)*x)%5 := by rw [link];exact loop.mul_right _
  rw [Nat.mul_mod] at mod5
  have high : 3≤v → p%8=7 := by
    intro ge
    have dv : 8∣p+1 := by rw [link];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 ge) _
    omega
  rcases child with ⟨one,legal⟩|forced
  · rw [one] at mod5
    rcases (show v%4=1 ∨ v%4=3 by omega) with h|h <;> rw [h] at mod5 <;> norm_num at mod5
    · exact Or.inl ⟨by omega,ivy_next link h legal⟩
    exact Or.inr (Or.inl ⟨by omega,high (by omega)⟩)
  have last : p%5=3 ∧ (v=1 → x%5=2) := by
    rcases (show v%4=1 ∨ v%4=3 by omega) with h|h <;>
      rcases forced with r|r <;> rw [h,r.1] at mod5 <;> norm_num at mod5 <;> omega
  refine Or.inr (Or.inr ⟨last.1,?_⟩)
  by_cases one : v=1
  · have := last.2 one
    unfold VioletForced at forced
    rw [one,pow_one] at link
    omega
  exact Or.inr (high (by omega))

theorem violet_phase (F : NettleForest) (prime : ∀x∈F.nodes,Nat.Prime x)
    (path : ∀p∈F.nodes,(F.kids p).card≤1) (pm : p∈F.nodes) :
    (p%5=1 ∧ Ivy (p-1)) ∨ VioletForced p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨v,x,link,lt,hx⟩ := nettle_step F path pm
    have five : p%5≠0 := by
      intro no
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (prime p pm)).mp
        (Nat.dvd_of_mod_eq_zero no)
      have := F.residue p pm
      omega
    apply violet_step link (F.residue p pm) five
    · exact hx.elim (fun h => by rw [h]) (F.residue x)
    rcases hx with rfl|xm
    · exact Or.inl ⟨rfl,Ivy.zero⟩
    exact ih x lt xm

#print axioms violet_step
#print axioms violet_phase

end FiveSeedForest
