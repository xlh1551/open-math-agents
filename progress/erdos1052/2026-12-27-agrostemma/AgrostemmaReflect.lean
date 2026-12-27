import AgrostemmaEligibility

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {C E R h i n p w x : ℕ} {S : Finset ℕ}

theorem ags_odd_hit (pp : p.Prime) (odd : p≠2)
    (shape : E=4*h+(1+4*i)) (md : E ≡ 1+4*i [MOD p]) : p∣h := by
  rw [shape] at md
  have four : Nat.Coprime p 4 := (Nat.coprime_two_right.mpr (pp.odd_of_ne_two odd)).pow_right 2
  exact four.dvd_of_dvd_mul_left (Nat.add_modEq_right_iff.mp md)

theorem ags_middle (wr : 4*w≤R) (rp : R<p) (wn : w≤n) (pd : p∣n)
    (md : E ≡ p+1-4*w [MOD p]) : E ≡ 1+4*(n-w) [MOD p] := by
  have low := md.add_right (4*w)
  rw [Nat.sub_add_cancel (by omega : 4*w≤p+1)] at low
  have one : p+1 ≡ 1 [MOD p] := Nat.modulus_add_modEq_iff.mpr (Nat.ModEq.refl _)
  have high : 1+4*(n-w)+4*w ≡ 1 [MOD p] := by
    rw [show 1+4*(n-w)+4*w=1+4*n by omega]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right pd 4)
  exact Nat.ModEq.add_right_cancel' (4*w) (low.trans (one.trans high.symm))

theorem ags_hit (wp : 0<w) (wr : 4*w≤R) (rx : R≤x) (eight : E%8=1)
    (cover : ∀n∈Icc w (C*x), n∉S →
      (∃ p : ℕ, p.Prime ∧ p≤R ∧ p∣n-w) ∨ (∃ p : ℕ, p.Prime ∧ R<p ∧ p≤x ∧ p∣n))
    (sm : ∀ p : ℕ, p.Prime → p≤x → E ≡ (if p≤R then 1 else p+1-4*w) [MOD p])
    (assigned : ∀n∈S, ∃ q : ℕ, q.Prime ∧ x^2<q ∧ q≤x^4 ∧ E ≡ 1+4*(n-w) [MOD q])
    (mem : n∈Icc w (C*x)) (shape : E=4*h+(1+4*(n-w))) :
    ∃ p : ℕ, p.Prime ∧ p≤x^4 ∧ p∣h := by
  have x2 : x≤x^2 := by nlinarith
  have x4 : x≤x^4 := le_self_pow₀ (by omega : 1≤x) (by decide : (4:ℕ)≠0)
  by_cases inside : n∈S
  · obtain ⟨q,qp,gt,le,md⟩ := assigned n inside
    exact ⟨q,qp,le,ags_odd_hit qp (by omega) shape md⟩
  rcases cover n mem inside with ⟨p,pp,pr,pd⟩|⟨p,pp,rp,px,pd⟩
  · have md := sm p pp (pr.trans rx)
    rw [if_pos pr] at md
    refine ⟨p,pp,pr.trans (rx.trans x4),?_⟩
    by_cases two : p=2
    · subst p
      omega
    exact ags_odd_hit pp two shape (md.trans
      (Nat.left_modEq_add_iff.mpr (dvd_mul_of_dvd_right pd 4)))
  have md := sm p pp px
  rw [if_neg rp.not_ge] at md
  exact ⟨p,pp,px.trans x4,ags_odd_hit pp (by omega) shape
    (ags_middle wr rp (mem_Icc.mp mem).1 pd md)⟩

theorem ags_reflect (wp : 0<w) (wr : 4*w≤R) (rx : R≤x) (eight : E%8=1)
    (room : 4*C*x+1≤x^2) (large : 8*x^4<E)
    (cover : ∀n∈Icc w (C*x), n∉S →
      (∃ p : ℕ, p.Prime ∧ p≤R ∧ p∣n-w) ∨ (∃ p : ℕ, p.Prime ∧ R<p ∧ p≤x ∧ p∣n))
    (sm : ∀ p : ℕ, p.Prime → p≤x → E ≡ (if p≤R then 1 else p+1-4*w) [MOD p])
    (assigned : ∀n∈S, ∃ q : ℕ, q.Prime ∧ x^2<q ∧ q≤x^4 ∧ E ≡ 1+4*(n-w) [MOD q])
    (hp : h.Prime) (top : 4*h≤E+1) : 4*h+4*C*x≤E+4*x := by
  by_contra bad
  have grow : x^2≤x^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have gt : x^4<h := by omega
  let n := w+(E-4*h)/4
  rw [mul_assoc 4 C x] at bad
  have mem : n∈Icc w (C*x) := by unfold n;exact mem_Icc.mpr ⟨by omega,by omega⟩
  have shape : E=4*h+(1+4*(n-w)) := by unfold n;omega
  obtain ⟨p,pp,le,dv⟩ := ags_hit wp wr rx eight cover sm assigned mem shape
  have eq := (Nat.prime_dvd_prime_iff_eq pp hp).mp dv
  omega

#print axioms ags_odd_hit
#print axioms ags_middle
#print axioms ags_hit
#print axioms ags_reflect

end FiveSeedForest
