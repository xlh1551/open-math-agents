import AbutilonWitness
import AbutilonRoom
import AbutilonMagnitude
import AbutilonEliminate
import AbutilonPositive

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem abt_no_bad (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime) (rp : r.Prime) (fac : e=p*r) (ml : 3≤m) (om : Odd m)
    (gap : r+t=m*(p-1)) (tt : t+1=2*k)
    (test : AbtTest m t k r Z (zphC e (bayWidth d) u) u c) : False := by
  let D := 2^k
  let M := 2^t
  let H := 2^((u+1)/2)
  let G := 2^(2*k-2)
  have dd : D=2^k := rfl
  have mm : M=2^t := rfl
  have hh : H=2^((u+1)/2) := rfl
  have gg : G=2^(2*k-2) := rfl
  obtain ⟨op,orr,ou,alt,q,large,small,eq8,md⟩ := abt_witness bad dist rfl hh fac
  have rm : r≤m*p := by have := abt_shift op gap;omega
  obtain ⟨mr,hp⟩ := abt_room ml rm tt test
  obtain ⟨a,b,zero,eq,div⟩ := abt_record pp rp op orr om ml mr fac gap tt dd mm alt md
  obtain ⟨nz,sharp⟩ := abt_nonzero op orr om ml gap tt dd mm ou hh alt large small eq
  obtain ⟨scale,win⟩ := test
  have lo := abt_bound op orr tt dd mm hh eq8 eq scale div nz
  rcases win with ⟨mz,hit⟩|⟨up,mk,high,hit⟩
  · have zp : 1≤Z := by
      by_contra! no
      rw [show Z=0 by omega] at mz
      norm_num at mz
      omega
    obtain ⟨jb,wb,lb⟩ := abt_coeff pp.pos zp mz rm tt dd mm gg ou hh hp alt small zero eq
    exact hit.not_ge (lo.trans (abt_growth m D (by simpa only [Int.natAbs_natCast] using jb)
      (by simpa only [Int.natAbs_natCast] using wb) lb))
  exact hit.not_ge (lo.trans (sharp up mk high))

theorem abt_point {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (rp : r.Prime) (fac : padicValNat 2 n=p*r)
    (ml : 3≤m) (om : Odd m) (gap : r+t=m*(p-1)) (tt : t+1=2*k) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    AbtTest m t k r Z (zphC e j u) u c → 4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u test
  by_contra! miss
  exact abt_no_bad ⟨n,S,H,free,rfl,miss⟩ rfl pp rp fac ml om gap tt test

#print axioms abt_no_bad
#print axioms abt_point

end FiveSeedForest
