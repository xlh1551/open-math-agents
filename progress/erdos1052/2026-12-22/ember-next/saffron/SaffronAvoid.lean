import SaffronPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem saffron_avoid (bad : PoppyBad e d) (pp : p.Prime) (oddp : p≠2)
    (small : p<2^bayHeight d-1) (i : ℕ) : ¬p∣(d-1)/2^i+1 := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  have no : ¬4*bayHeight d+Nat.log 2 E≤E+15 := Nat.not_le_of_gt fail
  have odd : Odd E := Nat.odd_iff.mpr (by have : E%6=1 := D.residue;omega)
  obtain ⟨large,width,_,_,low,cap,_⟩ := (gardenia_data D free).resolve_left no
  obtain ⟨F,m,_,val,_,mm,least,prime,_,cost,first⟩ := camellia_decode D free
  have dvd : F.value∣2^E+1 := by rw [val];exact free.2.1
  rw [cost] at fail
  have single := nerine_single F mm least odd dvd (by omega) (by omega)
  obtain ⟨dm,path⟩ := nettle_path F mm single (nettle_value_large F mm least)
  rw [val] at dm
  obtain ⟨y,l,hy,eq⟩ := saffron_path F path dm i
  rw [eq]
  intro dv
  rcases pp.dvd_mul.mp dv with tw|py
  · exact oddp ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow tw))
  rcases hy with rfl|ym
  · exact pp.not_dvd_one py
  have := (Nat.prime_dvd_prime_iff_eq pp (prime y ym)).mp py
  have := least y ym
  omega

theorem saffron_tail (bad : PoppyBad e d) (pp : p.Prime) (oddp : p≠2)
    (small : p<2^bayHeight d-1) (i j : ℕ) : ¬p∣((d-1)/2^i)/2^j+1 := by
  rw [Nat.div_div_eq_div_mul,←pow_add]
  exact saffron_avoid bad pp oddp small (i+j)

#print axioms saffron_avoid
#print axioms saffron_tail

end FiveSeedForest
