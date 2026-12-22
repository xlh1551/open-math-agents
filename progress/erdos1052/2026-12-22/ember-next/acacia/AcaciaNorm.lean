import AcaciaDescend

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem acacia_odd (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (pos : 0<u) : Odd q := by
  have ev := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : u≠0)) (elmDistance f (2^a)^2)
  apply Nat.odd_iff.mpr
  by_contra! no
  have := dvd_mul_of_dvd_right (show 2∣q by omega) f
  omega

theorem acacia_norm (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (pos : 0<u) :
    2^u≤q^2 ∨ q=1 ∧ AcaciaEnd u (a+u) (2^u*((2:ℤ)^a-f)) 1 := by
  have cast : (2:ℤ)^u*(elmDistance f (2^a):ℤ)^2+1=f*(q:ℤ) := by exact_mod_cast eq
  have sq : (elmDistance f (2^a):ℤ)^2+2*f*(2:ℤ)^a=(f:ℤ)^2+(2^a)^2 := by
    exact_mod_cast yew_square f (2^a)
  have dist : (elmDistance f (2^a):ℤ)^2=((2:ℤ)^a-f)^2 := by nlinarith only [sq]
  rw [dist] at cast
  obtain ⟨n,hn⟩ := acacia_odd eq pos
  have qo : Odd (q:ℤ) := ⟨n,by exact_mod_cast hn⟩
  let X := (2:ℤ)^u*((2:ℤ)^a-f)
  have cp : IsCoprime X 1 := ⟨0,1,by ring⟩
  have od : Odd (X+(q:ℤ)*1) := by
    obtain ⟨r,hr⟩ := dvd_mul_of_dvd_left (dvd_pow_self (2:ℤ) (by omega : u≠0)) ((2:ℤ)^a-f)
    obtain ⟨s,hs⟩ := qo
    refine ⟨r+s,?_⟩
    unfold X
    rw [hr,hs]
    ring
  have link : X^2+(q:ℤ)*X*1+2^u*(1:ℤ)^2=(q:ℤ)*2^(a+u) := by
    unfold X
    rw [pow_add]
    linear_combination (2:ℤ)^u*cast
  rcases acacia_descent pos qo (by omega) cp od link with bound | ⟨one,tail⟩
  · exact Or.inl (by exact_mod_cast bound)
  exact Or.inr ⟨by omega,tail⟩

theorem acacia_bound (big : 1<q) (pos : 0<u)
    (eq : 2^u*elmDistance f (2^a)^2+1=f*q) : 2^u≤q^2 :=
  (acacia_norm eq pos).resolve_right (fun h => by have := h.1;omega)

theorem acacia_parity {Z : ℤ} (zo : Odd Z) (large : 2≤u)
    (tail : AcaciaEnd u c (2^u*Z) 1) : 2*u≤c ∧ Even c := by
  obtain ⟨t,tk,no,σ,w,sign,eq⟩ := tail
  have tn : 0<t := by by_contra! h;have := no (by omega);omega
  have sz : (4:ℤ)≤2^u := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) large
  have sig : σ=1 := by
    rcases sign with one | neg
    · exact one
    have dvd : (2:ℤ)^u∣2 := by
      refine ⟨2*w-Z-((t-1:ℕ):ℤ),?_⟩
      linear_combination eq + neg
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) dvd
    omega
  rw [sig] at eq
  have rel : Z+((t-1:ℕ):ℤ)=2*w := by
    apply mul_left_cancel₀ (by positivity : (2:ℤ)^u≠0)
    linear_combination eq
  obtain ⟨i,hi⟩ := zo
  have ev : Even t := ⟨t/2,by omega⟩
  rw [tk,mul_comm 2 u]
  exact ⟨Nat.mul_le_mul_left _ (by omega),ev.mul_left _⟩

#print axioms acacia_odd
#print axioms acacia_norm
#print axioms acacia_bound
#print axioms acacia_parity

end FiveSeedForest
