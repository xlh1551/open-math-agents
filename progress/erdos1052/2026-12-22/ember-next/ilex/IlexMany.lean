import IlexPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 32000000

theorem ile_many (H : DorRun e d u g m t f x q a) (deep : b+528<a)
    (zeros : rdoV q m a (b+527)=(2^b-1)*2^527) :
    2528760948139150268710991174144187693300∣b := by
  have p11 := ile_divisor (p:=11) H (by unfold ileTest;decide +kernel) deep zeros
  have p13 := ile_divisor (p:=13) H (by unfold ileTest;decide +kernel) deep zeros
  have p19 := ile_divisor (p:=19) H (by unfold ileTest;decide +kernel) deep zeros
  have p29 := ile_divisor (p:=29) H (by unfold ileTest;decide +kernel) deep zeros
  have p53 := ile_divisor (p:=53) H (by unfold ileTest;decide +kernel) deep zeros
  have p59 := ile_divisor (p:=59) H (by unfold ileTest;decide +kernel) deep zeros
  have p67 := ile_divisor (p:=67) H (by unfold ileTest;decide +kernel) deep zeros
  have p83 := ile_divisor (p:=83) H (by unfold ileTest;decide +kernel) deep zeros
  have p101 := ile_divisor (p:=101) H (by unfold ileTest;decide +kernel) deep zeros
  have p107 := ile_divisor (p:=107) H (by unfold ileTest;decide +kernel) deep zeros
  have p139 := ile_divisor (p:=139) H (by unfold ileTest;decide +kernel) deep zeros
  have p149 := ile_divisor (p:=149) H (by unfold ileTest;decide +kernel) deep zeros
  have p163 := ile_divisor (p:=163) H (by unfold ileTest;decide +kernel) deep zeros
  have p173 := ile_divisor (p:=173) H (by unfold ileTest;decide +kernel) deep zeros
  have p179 := ile_divisor (p:=179) H (by unfold ileTest;decide +kernel) deep zeros
  have p197 := ile_divisor (p:=197) H (by unfold ileTest;decide +kernel) deep zeros
  have p227 := ile_divisor (p:=227) H (by unfold ileTest;decide +kernel) deep zeros
  have p269 := ile_divisor (p:=269) H (by unfold ileTest;decide +kernel) deep zeros
  have p293 := ile_divisor (p:=293) H (by unfold ileTest;decide +kernel) deep zeros
  have p317 := ile_divisor (p:=317) H (by unfold ileTest;decide +kernel) deep zeros
  have p347 := ile_divisor (p:=347) H (by unfold ileTest;decide +kernel) deep zeros
  have p373 := ile_divisor (p:=373) H (by unfold ileTest;decide +kernel) deep zeros
  have p389 := ile_divisor (p:=389) H (by unfold ileTest;decide +kernel) deep zeros
  have p419 := ile_divisor (p:=419) H (by unfold ileTest;decide +kernel) deep zeros
  have p443 := ile_divisor (p:=443) H (by unfold ileTest;decide +kernel) deep zeros
  have p467 := ile_divisor (p:=467) H (by unfold ileTest;decide +kernel) deep zeros
  have p509 := ile_divisor (p:=509) H (by unfold ileTest;decide +kernel) deep zeros
  exact (by decide +kernel : 2528760948139150268710991174144187693300∣
    (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (11-1) (Nat.lcm (13-1) (19-1))) (Nat.lcm (29-1) (Nat.lcm (53-1) (59-1)))) (Nat.lcm (Nat.lcm (67-1) (Nat.lcm (83-1) (101-1))) (Nat.lcm (Nat.lcm (107-1) (139-1)) (Nat.lcm (149-1) (163-1))))) (Nat.lcm (Nat.lcm (Nat.lcm (173-1) (Nat.lcm (179-1) (197-1))) (Nat.lcm (Nat.lcm (227-1) (269-1)) (Nat.lcm (293-1) (317-1)))) (Nat.lcm (Nat.lcm (347-1) (Nat.lcm (373-1) (389-1))) (Nat.lcm (Nat.lcm (419-1) (443-1)) (Nat.lcm (467-1) (509-1))))))).trans
    (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd p11 (Nat.lcm_dvd p13 p19)) (Nat.lcm_dvd p29 (Nat.lcm_dvd p53 p59))) (Nat.lcm_dvd (Nat.lcm_dvd p67 (Nat.lcm_dvd p83 p101)) (Nat.lcm_dvd (Nat.lcm_dvd p107 p139) (Nat.lcm_dvd p149 p163)))) (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd p173 (Nat.lcm_dvd p179 p197)) (Nat.lcm_dvd (Nat.lcm_dvd p227 p269) (Nat.lcm_dvd p293 p317))) (Nat.lcm_dvd (Nat.lcm_dvd p347 (Nat.lcm_dvd p373 p389)) (Nat.lcm_dvd (Nat.lcm_dvd p419 p443) (Nat.lcm_dvd p467 p509)))))

#print axioms ile_many

end FiveSeedForest
