import NasturtiumResidues

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure NastPrefix (n x A a c : ℕ) : Prop where
  zero : Ivy x
  one : Ivy (x/2^n)
  two : Ivy (x/2^n/2^n)
  three : Ivy (x/2^n/2^n/2^n)
  d₀ : x%2^n+1+A*1=2^n
  d₁ : x/2^n%2^n+1+A*a=2^n
  d₂ : x/2^n/2^n%2^n+1+A*(a^2+c)=2^n
  tail : (2^n)^2∣x/2^n/2^n/2^n+1+A*((a^3+3*a*c)+2^n*(a^4+6*a^2*c+2*c^2))
  common : 15∣A
  index : n%4=0

theorem nast_prefix (np : 0<n) (legal : Ivy x) (oa : Odd A) (odd : Odd a)
    (ct : c=2^t*A^2) (tp : 0<t) (room : A*(a^2+c)<2^n)
    (dv : (2^n)^5∣x+1+A*nastSeries a c (2^n)) : NastPrefix n x A a c := by
  have ap := odd.pos
  have s₀ : A*1<2^n := (Nat.mul_le_mul_left _ (by nlinarith : 1≤a^2+c)).trans_lt room
  have s₁ : A*a<2^n := (Nat.mul_le_mul_left _ (by nlinarith : a≤a^2+c)).trans_lt room
  have ec : 2∣c := by rw [ct];exact dvd_mul_of_dvd_left (dvd_pow_self 2 tp.ne') _
  have s := Nat.odd_iff.mp (odd.pow : Odd (a^2))
  have t3 := Nat.odd_iff.mp (odd.pow : Odd (a^3))
  have ec3 := dvd_mul_of_dvd_right ec (3*a)
  have oc : Odd (a^2+c) := Nat.odd_iff.mpr (by omega)
  have od : Odd (a^3+3*a*c) := Nat.odd_iff.mpr (by omega)
  unfold nastSeries at dv
  obtain ⟨h₀,l₁,d₁,r₀⟩ := nast_digit (i:=3) np legal s₀ (nast_odd np oa odd) dv
  obtain ⟨h₁,l₂,d₂,r₁⟩ := nast_digit (i:=2) np l₁ s₁ (nast_odd np oa oc) d₁
  obtain ⟨h₂,l₃,d₃,r₂⟩ := nast_digit (i:=1) np l₂ room (nast_odd np oa od) d₂
  rw [ct] at r₂
  have hit := nast_common r₀ r₁ r₂
  exact ⟨legal,l₁,l₂,l₃,h₀,h₁,h₂,d₃,hit.1,nast_cycle hit.2⟩

#print axioms nast_prefix

end FiveSeedForest
