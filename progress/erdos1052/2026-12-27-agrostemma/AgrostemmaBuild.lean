import AgrostemmaSpares
import AgrostemmaSystem
import AgrostemmaReflect

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {C D R X Y t x : ℕ}

theorem ags_fresh (ht : 16≤t) (xx : x=2^(2*t)) :
    ∃ T : Finset ℕ, x/t≤T.card ∧ ∀p∈T,p.Prime ∧ x^2<p ∧ p≤x^4 := by
  have exp : x^2=2^(2*(2*t)) := by rw [xx,←pow_mul];congr 1;ring
  obtain ⟨T,le,fresh⟩ := agr_lower (by omega : 16≤2*t) exp
  have two : 2≤x := by have := agr_large_power ht;omega
  refine ⟨T,le_trans ?_ le,?_⟩
  · apply (Nat.le_div_iff_mul_le (by omega : 0<2*t)).mpr
    calc
      _ = 2*(x/t*t) := by ring
      _ ≤ 2*x := Nat.mul_le_mul_left _ (Nat.div_mul_le_self x t)
      _ ≤ x^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ two
  intro p hp
  have hit := fresh p hp
  rw [←pow_mul] at hit
  exact hit

theorem ags_large (lo : x^4<Y) : 8*x^4<agsNorm X Y := by
  have sq : 8*Y+1≤(8*Y+1)^2 := by nlinarith
  unfold agsNorm
  omega

theorem ags_build (cp : 3≤C) (ht : 16≤t) (xx : x=2^(2*t))
    (cut : D=2^(16*C*C.factorial)) (cd : C≤D)
    (rr : R=4*D.factorial) (rx : R≤x) (room : 4*C*x+1≤x^2)
    (smooth : 2*t*R.factorial*C*2^t≤x) :
    ∃ X Y : ℕ, x^4<Y ∧ Y≤x^4+2^(10*x) ∧ X<2^(10*x)*(8*Y+1) ∧
      agsNorm X Y%8=1 ∧ (∀ p : ℕ, p.Prime → p∣agsNorm X Y → x<p ∧ p%6=1) ∧
      ∀ h : ℕ, h.Prime → 4*h≤agsNorm X Y+1 → 4*h+4*C*x≤agsNorm X Y+4*x := by
  obtain ⟨w,S,wp,wr,sub,small,cover⟩ := ags_spares cp ht xx cut cd rr rx smooth
  obtain ⟨T,ct,fresh⟩ := ags_fresh ht xx
  obtain ⟨F,b,cap,ok,base,assigned⟩ :=
    ags_system xx (by omega) rx wp wr room sub small (small.trans ct) fresh
  have tiny (p : ℕ) (mem : p∈F) (le : p≤3) : b p=1 := by
    rw [(base p (ok p mem).1 (by omega)).2,if_pos (by omega : p≤R)]
  obtain ⟨X,Y,lo,hi,top,co,hit⟩ := ags_lift (x^4) ok tiny
  have eight := ags_mod_eight X Y
  have safe (p : ℕ) (pp : p.Prime) (px : p≤x) : ¬ p∣agsNorm X Y := by
    have mem := (base p pp px).1
    exact ags_safe (ok p mem).2.1 (ok p mem).2.2 (hit p mem)
  have sm (p : ℕ) (pp : p.Prime) (px : p≤x) :
      agsNorm X Y ≡ (if p≤R then 1 else p+1-4*w) [MOD p] := by
    obtain ⟨mem,eq⟩ := base p pp px
    rw [←eq]
    exact hit p mem
  have used (n : ℕ) (hn : n∈S) :
      ∃ q : ℕ, q.Prime ∧ x^2<q ∧ q≤x^4 ∧ agsNorm X Y ≡ 1+4*(n-w) [MOD q] := by
    obtain ⟨q,mem,gt,le,eq⟩ := assigned n hn
    refine ⟨q,(ok q mem).1,gt,le,?_⟩
    rw [←eq]
    exact hit q mem
  refine ⟨X,Y,lo,by omega,top.trans_le (Nat.mul_le_mul_right _ cap),eight,?_,?_⟩
  · intro p pp dvd
    exact ags_eligible (by omega) co safe pp dvd
  intro h hp bound
  exact ags_reflect wp wr rx eight room (ags_large lo) cover sm used hp bound

#print axioms ags_fresh
#print axioms ags_large
#print axioms ags_build

end FiveSeedForest
