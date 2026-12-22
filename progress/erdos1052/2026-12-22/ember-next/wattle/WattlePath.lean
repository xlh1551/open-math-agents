import VioletForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- An admissible path, allowing a shortened step to a virtual parent. -/
inductive WattlePath : ℕ → Prop
  | base : WattlePath 1
  | step {p v x : ℕ} (link : p+1=2^v*x) (phase : v%4=1)
      (lo : 1≤p%7) (hi : p%7≤5) (child : WattlePath x) : WattlePath p

theorem wattle_state (H : WattlePath p) : 1≤p%7 ∧ p%7≤5 := by
  cases H with
  | base => decide
  | step _ _ lo hi _ => exact ⟨lo,hi⟩

theorem wattle_back (link : p+1=2^v*x) (p3 : p%3=1) (p5 : p%5=1) (x3 : x%3=1)
    (child : x%5=1 ∨ VioletForced x) : x%5=1 ∧ v%4=1 := by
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
  unfold VioletForced at child
  rcases (show v%4=1 ∨ v%4=3 by omega) with ph|ph <;>
    rcases child with r|r|r
  · rw [ph,r] at mod5
    exact ⟨r,ph⟩
  all_goals
    first | rw [ph,r.1] at mod5 | rw [ph,r] at mod5
    norm_num at mod5
    omega

theorem wattle_chain (F : NettleForest) (prime : ∀x∈F.nodes,Nat.Prime x)
    (path : ∀p∈F.nodes,(F.kids p).card≤1) (pm : p∈F.nodes) (p5 : p%5=1) :
    WattlePath p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨v,x,link,lt,hx⟩ := nettle_step F path pm
    have choice : x%5=1 ∨ VioletForced x := by
      rcases hx with rfl|xm
      · exact Or.inl rfl
      exact (violet_phase F prime path xm).imp_left And.left
    obtain ⟨one,phase⟩ := wattle_back link (F.residue p pm) p5
      (hx.elim (fun eq => by rw [eq]) (F.residue x)) choice
    have child : WattlePath x := hx.elim (fun eq => eq.symm ▸ WattlePath.base) (fun xm => ih x lt xm one)
    have seven : Nat.Prime 7 := by decide
    have nd : ¬7∣p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq seven (prime p pm)).mp h
      omega
    have ns : ¬7∣p+1 := by
      rw [link]
      intro h
      rcases seven.dvd_mul.mp h with dv|dv
      · have := seven.dvd_of_dvd_pow dv
        omega
      have := wattle_state child
      omega
    exact WattlePath.step link phase (by omega) (by omega) child

theorem wattle_path (F : NettleForest) (prime : ∀x∈F.nodes,Nat.Prime x)
    (mm : m∈F.nodes) (single : ∀p∈F.leaves,p=m) (big : 1<F.value)
    (odd : Odd e) (dvd : F.value∣2^e+1) : WattlePath F.value := by
  obtain ⟨dm,path⟩ := nettle_path F mm single big
  rcases violet_phase F prime path dm with ok|no
  · exact wattle_chain F prime path dm ok.1
  have := violet_eight (prime _ dm) (by have := F.residue _ dm;omega) odd dvd
  unfold VioletForced at no
  omega

#print axioms wattle_state
#print axioms wattle_back
#print axioms wattle_chain
#print axioms wattle_path

end FiveSeedForest
