import LindenGrid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

def lindenAt (u r w i : ℕ) := 2*u-r*i-w-256

def lindenColor (f u r w i : ℕ) := f/2^lindenAt u r w i%2^256

def LindenCorner (q u r t w i k p : ℕ) : Prop :=
  ∃X Y z : ℕ, q^2+2^u+2^(lindenAt u r w i+256)*z ≡ 0 [MOD q^3] ∧
    Y ≡ X+q^2*(k*p*t^2*z) [MOD q^3] ∧ 2^255*elmDistance X Y<q^3

theorem linden_scale (C : ℕ) (cap : C^32≤2^128*(2^256)^15) : 4*C≤2^126 := by
  apply (Nat.pow_le_pow_iff_left (by decide : (32:ℕ)≠0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ cap).trans
  rw [show (4:ℕ)^32=2^64 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add]

theorem linden_words : 4*(ivyWords 256).card≤2^126 :=
  linden_scale _ (ivy_power 256)

theorem linden_span (le : r*i+w+263≤u) : u+7≤lindenAt u r w i ∧
    lindenAt u r w i+256+r*i+w=2*u := by unfold lindenAt;omega

theorem linden_word (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (legal : Ivy (f-1)) (le : r*i+w+263≤u) : lindenColor f u r w i∈ivyWords 256 := by
  have := (linden_span le).1
  exact ivy_block legal (ivy_odd eq (by omega)) _ (by omega)

theorem linden_read (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (wide : q≤2^r) (high : 4*r+14≤u) (le : r*i+w+263≤u) :
    ∃z : ℕ,q^3*lindenColor f u r w i≤2^256*z ∧
      2^256*z<q^3*(lindenColor f u r w i+1) ∧
      q^2+2^u+2^(lindenAt u r w i+256)*z ≡ 0 [MOD q^3] := by
  have odd := beech_odd eq (by omega)
  have qp : 0<q := by omega
  have scale : q^2≤2^u := (Nat.pow_le_pow_left wide 2).trans
    (by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega))
  have depth := alder_depth eq odd (by omega) wide (by omega)
    (by decide : 0<1) (by omega)
  obtain ⟨low,top⟩ := linden_span le
  have cap : q^2+2^u<2^lindenAt u r w i := by
    have := Nat.pow_le_pow_right (by decide : 0<2) low
    rw [pow_add] at this
    have : 0<2^u := by positivity
    omega
  apply ivy_read (by positivity) cap
  have hit := alder_mod (k:=lindenAt u r w i+256) eq odd (by decide : 0<2) (by omega) (by omega)
  rwa [ivy_poly,show 2*2-1=3 by decide] at hit

#print axioms linden_scale
#print axioms linden_words
#print axioms linden_span
#print axioms linden_word
#print axioms linden_read

end FiveSeedForest
