import AntirrhinumSieve
import AntirrhinumMass
import AntirrhinumSmall

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {W : Finset ℕ} {s N Z : ℕ}

def AtrSafe (e : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 8192≤p → p<e → ¬p∣e ∧ (p%3=2 → ¬e ≡ 2 [MOD p])

theorem atr_high (sp : 0<s) (zp : 0<Z) (cover : AlyCover Z)
    (room : 2^(512*(31*s))≤N) (sub : W⊆range N)
    (safe : ∀ e∈W, 2^(2*(31*s))<e ∧ AtrSafe e) :
    (W.card:ℚ)^2*(s:ℚ)^3*(alyEuler Z)^4 ≤ 64*(N:ℚ)^2 := by
  have space : ((2:ℕ)^(128*(31*s)))^4≤N := by
    rw [←pow_mul,show 128*(31*s)*4=512*(31*s) by ring]
    exact room
  have np : 0<N := (by positivity : 0<(2:ℕ)^(512*(31*s))).trans_le room
  have bd : (W.card:ℚ)*atrMass s≤4*(N:ℚ) := by
    refine atr_sieve ?_ ?_ (atr_card s) space np (atr_one s) sub ?_
    · intro A ha p hp
      exact ⟨(atr_pr ha hp).1,(atr_pr ha hp).2.1⟩
    · exact fun _ ha => atr_size ha
    intro e he A ha p hp
    obtain ⟨pp,big,hi⟩ := atr_pr ha hp
    exact (safe e he).2 p pp big (hi.trans_lt (safe e he).1)
  have pos := (by norm_num : (0:ℚ)≤1).trans (atr_one s)
  calc
    _ = (W.card:ℚ)^2*((s:ℚ)^3*(alyEuler Z)^4) := mul_assoc _ _ _
    _ ≤ (W.card:ℚ)^2*(2*atrMass s)^2 :=
      mul_le_mul_of_nonneg_left (atr_mass sp zp cover) (sq_nonneg _)
    _ = 4*((W.card:ℚ)*atrMass s)^2 := by ring
    _ ≤ 4*(4*(N:ℚ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) pos) bd 2) (by norm_num)
    _ = _ := by ring

theorem atr_bound (sp : 0<s) (zp : 0<Z) (cover : AlyCover Z)
    (room : 2^(512*(31*s))≤N) (sub : W⊆range N) (ok : ∀ e∈W, 17≤e → AtrSafe e) :
    (W.card:ℚ)^2*(s:ℚ)^3*(alyEuler Z)^4 ≤ 130*(N:ℚ)^2 := by
  let X := (2:ℕ)^(2*(31*s))
  let U := W.filter fun e => e≤X
  let V := W.filter fun e => X<e
  have all : W⊆U∪V := by
    intro e he
    exact mem_union.mpr ((le_or_gt e X).imp (fun h => mem_filter.mpr ⟨he,h⟩)
      (fun h => mem_filter.mpr ⟨he,h⟩))
  have low : 17≤X :=
    (by decide : 17≤(2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have upper : alyEuler Z≤1 := by
    apply prod_le_one
    · intro p hp
      have h : (1:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℚ)<p)).mpr (by simpa using h.le))
    exact fun p _ => sub_le_self _ (by positivity)
  refine atr_join (aly_euler_pos Z).le upper all
    (atr_small U sp room fun _ h => (mem_filter.mp h).2)
    (atr_high sp zp cover room ((filter_subset _ _).trans sub) ?_)
  intro e he
  obtain ⟨mem,gt⟩ := mem_filter.mp he
  exact ⟨gt,ok e mem (low.trans (le_of_lt gt))⟩

#print axioms atr_high
#print axioms atr_bound

end FiveSeedForest
