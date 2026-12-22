import OrlayaCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem or_prime (bad : PoppyBad e d) (i : ℕ) (large : 1<(d-1)/2^i+1)
    (oddp : ¬2∣(d-1)/2^i+1) : ((d-1)/2^i+1).Prime := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  have no : ¬4*bayHeight d+Nat.log 2 E≤E+15 := Nat.not_le_of_gt fail
  have odd : Odd E := Nat.odd_iff.mpr (by have : E%6=1 := D.residue;omega)
  obtain ⟨elarge,width,_,_,low,cap,_⟩ := (gardenia_data D free).resolve_left no
  obtain ⟨F,m,_,val,_,mm,least,prime,_,cost,first⟩ := camellia_decode D free
  have dvd : F.value∣2^E+1 := by rw [val];exact free.2.1
  rw [cost] at fail
  have single := nerine_single F mm least odd dvd (by omega) (by omega)
  obtain ⟨dm,path⟩ := nettle_path F mm single (nettle_value_large F mm least)
  rw [val] at dm
  obtain ⟨y,l,hy,eq⟩ := saffron_path F path dm i
  rw [eq] at large oddp ⊢
  have zero : l=0 := by
    by_contra h
    exact oddp (dvd_mul_of_dvd_left (dvd_pow_self 2 h) y)
  rw [zero,pow_zero,one_mul] at large ⊢
  rcases hy with rfl|ym
  · omega
  exact prime y ym

def OrPath (d j h a : ℕ) : Prop :=
  ∀ i≤a, (d-1)/2^(j-h-i)=2^i*(2^h-2) ∧ (2^i*(2^h-2)+1).Prime

theorem or_path (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (large : 2*g<u)
    (fit : a≤bayWidth d-bayHeight d) (thin : 2^(a+1)*ngRoom e u g≤5*e) :
    OrPath d (bayWidth d) (bayHeight d) a := by
  obtain ⟨_,k,q,H,lower,_⟩ := ng_data bad dist gap large
  have band := bell_band bad H
  have sc := H.scale
  have gp := H.gap
  have close := or_near band H.upper (by omega) lower thin
  have big := H.lower.high
  have hj := H.lower.ha
  have height : 2≤bayHeight d := by omega
  intro i le
  have eq := or_cut (Nat.sub_add_cancel hj).symm height band.sum band.high close fit le
  refine ⟨eq,?_⟩
  obtain ⟨pos,odd⟩ := or_odd height i
  rw [←eq] at pos odd ⊢
  exact or_prime bad _ pos odd

#print axioms or_prime
#print axioms or_path

end FiveSeedForest
