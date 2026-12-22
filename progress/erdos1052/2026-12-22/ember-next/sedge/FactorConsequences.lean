import FactorShape

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem factor_shape_of_large_band (bad : PoppyBad e d) (band : 32≤Nat.log 2 e → 4*e≤8*bayWidth d+27*Nat.log 2 e) :
    e.Prime ∨ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 1777≤p ∧ 1987≤r ∧ p≤r ∧ e=p*r := by
  have big := (quill_facts bad).2.2.1
  have hp := Nat.minFac_prime (show e≠1 by omega)
  have lo := (factor_first bad hp (Nat.minFac_dvd e)).1
  obtain ⟨r,eq⟩ := Nat.minFac_dvd e
  by_cases one : r=1
  · left
    rw [one,mul_one] at eq
    exact (congrArg Nat.Prime eq).mpr hp
  have large : 1<r := by
    by_contra! no
    rw [show r=0 by omega,mul_zero] at eq
    omega
  obtain ⟨le,high⟩ := factor_second bad eq large
  have pr : r.Prime := by
    by_contra no
    exact factor_contradiction bad eq large no band
  have rr := Nat.minFac_le (show 0<r by omega)
  exact Or.inr ⟨_,_,hp,pr,lo,high.trans rr,le.trans rr,eq⟩

theorem factor_shape (bad : PoppyBad e d) (band : 4*e≤8*bayWidth d+27*Nat.log 2 e) :
    e.Prime ∨ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 1777≤p ∧ 1987≤r ∧ p≤r ∧ e=p*r :=
  factor_shape_of_large_band bad (fun _ => band)

theorem factor_quill (bad : PoppyBad e d) (band : 5*e≤10*bayWidth d+31*Nat.log 2 e+60) :
    e.Prime ∨ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 1777≤p ∧ 1987≤r ∧ p≤r ∧ e=p*r :=
  factor_shape_of_large_band bad (by intro;omega)

theorem factor_near (bad : PoppyBad e d) (near : e≤2*bayWidth d+Nat.log 2 e+2) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 1777≤p ∧ 1987≤r ∧ p≤r ∧ e=p*r := by
  have big := (quill_facts bad).2.2.1
  have := (nerine_growth (show 361≤e by omega)).1
  apply (factor_shape bad (by omega)).resolve_left
  intro prime
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  exact fail.not_ge (jade_range D free prime (Or.inl near))

theorem factor_near_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (near : padicValNat 2 n≤2*bayWidth d+Nat.log 2 (padicValNat 2 n)+2)
    (small : padicValNat 2 n<1777*1987) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  obtain ⟨p,r,_,_,lo,hi,_,eq⟩ := factor_near (d:=d) ⟨n,S,D,free,rfl,fail⟩ near
  exact small.not_ge ((Nat.mul_le_mul lo hi).trans_eq eq.symm)


theorem factor_prime (bad : PoppyBad e d) (small : e<1777*1987) : e.Prime := by
  have big := (quill_facts bad).2.2.1
  have hp := Nat.minFac_prime (show e≠1 by omega)
  have low := (factor_first bad hp (Nat.minFac_dvd e)).1
  obtain ⟨r,eq⟩ := Nat.minFac_dvd e
  by_cases one : r=1
  · rw [one,mul_one] at eq
    exact (congrArg Nat.Prime eq).mpr hp
  have large : 1<r := by
    by_contra! no
    rw [show r=0 by omega,mul_zero] at eq
    omega
  have hi := (factor_second bad eq large).2.trans (Nat.minFac_le (by omega : 0<r))
  exact (small.not_ge ((Nat.mul_le_mul low hi).trans_eq eq.symm)).elim

theorem factor_composite {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (small : padicValNat 2 n<1777*1987) (np : ¬Nat.Prime (padicValNat 2 n)) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  exact np (factor_prime (d:=d) ⟨n,S,D,free,rfl,fail⟩ small)


theorem factor_upper (bad : PoppyBad e d) (upper : e<2*bayWidth d) (small : e<2^61) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 1777≤p ∧ 1987≤r ∧ p<r ∧
      e=p*r ∧ r≤14*p*Nat.log 2 e := by
  obtain ⟨p,r,hp,hr,lo,hi,le,eq⟩ := factor_near bad (by omega)
  have strict : p<r := by
    apply lt_of_le_of_ne le
    intro same
    have sq : e=p^2 := by rw [←same] at eq;rw [pow_two];exact eq
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    exact small.not_ge (((nerine_failure D free hp sq).resolve_left fail.not_ge).2 upper).1
  refine ⟨p,r,hp,hr,lo,hi,strict,eq,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  rw [←eq,show p*(14*p*Nat.log 2 e)=14*p^2*Nat.log 2 e by ring]
  exact sedge_upper bad hp.one_lt ⟨r,eq⟩ (by omega)

#print axioms factor_shape_of_large_band
#print axioms factor_shape
#print axioms factor_quill
#print axioms factor_near
#print axioms factor_near_height
#print axioms factor_prime
#print axioms factor_composite
#print axioms factor_upper

end FiveSeedForest
