import AgrostemmaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {C D R P X Y x t : ℕ}

-- Retain the common modulus and allow both coordinates to be translated.
structure AjgGrid (C x P X Y : ℕ) : Prop where
  lower : x≤P
  cap : P≤2^(10*x)
  lo : x^4<Y
  hi : Y≤x^4+P
  small : X<P*(8*Y+1)
  co : Nat.Coprime (8*X) (8*Y+1)
  carry : ∀ E : ℕ, E ≡ agsNorm X Y [MOD P] → E%8=1 → 8*x^4<E →
    P.Coprime E ∧ (∀ p : ℕ, p.Prime → p≤x → ¬p∣E) ∧
      ∀ h : ℕ, h.Prime → 4*h≤E+1 → 4*h+4*C*x≤E+4*x

theorem ajg_grid (cp : 3≤C) (ht : 16≤t) (xx : x=2^(2*t))
    (cut : D=2^(16*C*C.factorial)) (cd : C≤D)
    (rr : R=4*D.factorial) (rx : R≤x) (room : 4*C*x+1≤x^2)
    (smooth : 2*t*R.factorial*C*2^t≤x) :
    ∃ P X Y : ℕ, AjgGrid C x P X Y := by
  obtain ⟨w,S,wp,wr,sub,small,cover⟩ := ags_spares cp ht xx cut cd rr rx smooth
  obtain ⟨T,ct,fresh⟩ := ags_fresh ht xx
  obtain ⟨F,b,cap,ok,base,assigned⟩ :=
    ags_system xx (by omega) rx wp wr room sub small (small.trans ct) fresh
  have tiny (p : ℕ) (mem : p∈F) (le : p≤3) : b p=1 := by
    rw [(base p (ok p mem).1 (by omega)).2,if_pos (by omega : p≤R)]
  obtain ⟨X,Y,lo,hi,top,co,localHit⟩ := ags_lift (x^4) ok tiny
  let P := ∏p∈F,p
  have incl : x.primesLE⊆F := fun p hp =>
    (base p (Nat.prime_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp)).1
  have low : x≤P := by
    apply (le_primorial_self (n:=x)).trans
    rw [primorial_eq_prod_primesLE]
    exact Nat.le_of_dvd (prod_pos fun p hp => (ok p hp).1.pos)
      (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) incl)
  refine ⟨P,X,Y,low,cap,lo,hi,top,co,?_⟩
  intro E same eight large
  have hit (p : ℕ) (mem : p∈F) : E ≡ b p [MOD p] := by
    have dv : p∣P := dvd_prod_of_mem (fun r : ℕ => r) mem
    exact (same.of_dvd dv).trans (localHit p mem)
  have good (p : ℕ) (mem : p∈F) : ¬p∣E :=
    ags_safe (ok p mem).2.1 (ok p mem).2.2 (hit p mem)
  have all : P.Coprime E := Nat.coprime_prod_left_iff.mpr fun p hp =>
    (ok p hp).1.coprime_iff_not_dvd.mpr (good p hp)
  have safe (p : ℕ) (pp : p.Prime) (px : p≤x) : ¬p∣E := good p (base p pp px).1
  have sm (p : ℕ) (pp : p.Prime) (px : p≤x) :
      E ≡ (if p≤R then 1 else p+1-4*w) [MOD p] := by
    obtain ⟨mem,eq⟩ := base p pp px
    rw [←eq]
    exact hit p mem
  have used (n : ℕ) (hn : n∈S) :
      ∃ q : ℕ, q.Prime ∧ x^2<q ∧ q≤x^4 ∧ E ≡ 1+4*(n-w) [MOD q] := by
    obtain ⟨q,mem,gt,le,eq⟩ := assigned n hn
    refine ⟨q,(ok q mem).1,gt,le,?_⟩
    rw [←eq]
    exact hit q mem
  refine ⟨all,safe,?_⟩
  intro h hp bound
  exact ags_reflect wp wr rx eight room large cover sm used hp bound

theorem ajg_preserve {U V : ℕ} (grid : AjgGrid C x P X Y) (large : 3≤x)
    (left : U ≡ X [MOD P]) (right : V ≡ Y [MOD P]) (lo : x^4<V)
    (co : Nat.Coprime (8*U) (8*V+1)) :
    P.Coprime (agsNorm U V) ∧ agsNorm U V%8=1 ∧
      (∀ p : ℕ, p.Prime → p∣agsNorm U V → x<p ∧ p%6=1) ∧
      ∀ h : ℕ, h.Prime → 4*h≤agsNorm U V+1 → 4*h+4*C*x≤agsNorm U V+4*x := by
  have eight := ags_mod_eight U V
  obtain ⟨unit,safe,gap⟩ := grid.carry _ (ags_congr left right) eight (ags_large lo)
  exact ⟨unit,eight,fun _ pp dv => ags_eligible large co safe pp dv,gap⟩

#print axioms ajg_grid
#print axioms ajg_preserve

end FiveSeedForest
