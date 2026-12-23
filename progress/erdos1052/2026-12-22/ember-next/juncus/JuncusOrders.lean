import JuncusGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 32000000

theorem jnc_many {W : ℕ} (H : JncRun e d W k n l) (lg : 65536≤e)
    (left : 507≤k) (right : 507≤l) :
    2528760948139150268710991174144187693300∣n := by
  have get : ∀ p, ileTest p → p-1∣n := by
    intro p test
    obtain ⟨pr,oddp,sm,exp,order⟩ := test
    exact jnc_period H ⟨pr,oddp,exp,order⟩ (by omega) (by omega) (by omega)
  have p11 := get 11 (by unfold ileTest;decide +kernel)
  have p13 := get 13 (by unfold ileTest;decide +kernel)
  have p19 := get 19 (by unfold ileTest;decide +kernel)
  have p29 := get 29 (by unfold ileTest;decide +kernel)
  have p53 := get 53 (by unfold ileTest;decide +kernel)
  have p59 := get 59 (by unfold ileTest;decide +kernel)
  have p67 := get 67 (by unfold ileTest;decide +kernel)
  have p83 := get 83 (by unfold ileTest;decide +kernel)
  have p101 := get 101 (by unfold ileTest;decide +kernel)
  have p107 := get 107 (by unfold ileTest;decide +kernel)
  have p139 := get 139 (by unfold ileTest;decide +kernel)
  have p149 := get 149 (by unfold ileTest;decide +kernel)
  have p163 := get 163 (by unfold ileTest;decide +kernel)
  have p173 := get 173 (by unfold ileTest;decide +kernel)
  have p179 := get 179 (by unfold ileTest;decide +kernel)
  have p197 := get 197 (by unfold ileTest;decide +kernel)
  have p227 := get 227 (by unfold ileTest;decide +kernel)
  have p269 := get 269 (by unfold ileTest;decide +kernel)
  have p293 := get 293 (by unfold ileTest;decide +kernel)
  have p317 := get 317 (by unfold ileTest;decide +kernel)
  have p347 := get 347 (by unfold ileTest;decide +kernel)
  have p373 := get 373 (by unfold ileTest;decide +kernel)
  have p389 := get 389 (by unfold ileTest;decide +kernel)
  have p419 := get 419 (by unfold ileTest;decide +kernel)
  have p443 := get 443 (by unfold ileTest;decide +kernel)
  have p467 := get 467 (by unfold ileTest;decide +kernel)
  have p509 := get 509 (by unfold ileTest;decide +kernel)
  exact (by decide +kernel : 2528760948139150268710991174144187693300∣
    (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (11-1) (Nat.lcm (13-1) (19-1))) (Nat.lcm (29-1) (Nat.lcm (53-1) (59-1)))) (Nat.lcm (Nat.lcm (67-1) (Nat.lcm (83-1) (101-1))) (Nat.lcm (Nat.lcm (107-1) (139-1)) (Nat.lcm (149-1) (163-1))))) (Nat.lcm (Nat.lcm (Nat.lcm (173-1) (Nat.lcm (179-1) (197-1))) (Nat.lcm (Nat.lcm (227-1) (269-1)) (Nat.lcm (293-1) (317-1)))) (Nat.lcm (Nat.lcm (347-1) (Nat.lcm (373-1) (389-1))) (Nat.lcm (Nat.lcm (419-1) (443-1)) (Nat.lcm (467-1) (509-1))))))).trans
    (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd p11 (Nat.lcm_dvd p13 p19)) (Nat.lcm_dvd p29 (Nat.lcm_dvd p53 p59))) (Nat.lcm_dvd (Nat.lcm_dvd p67 (Nat.lcm_dvd p83 p101)) (Nat.lcm_dvd (Nat.lcm_dvd p107 p139) (Nat.lcm_dvd p149 p163)))) (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd p173 (Nat.lcm_dvd p179 p197)) (Nat.lcm_dvd (Nat.lcm_dvd p227 p269) (Nat.lcm_dvd p293 p317))) (Nat.lcm_dvd (Nat.lcm_dvd p347 (Nat.lcm_dvd p373 p389)) (Nat.lcm_dvd (Nat.lcm_dvd p419 p443) (Nat.lcm_dvd p467 p509)))))

#print axioms jnc_many

end FiveSeedForest
