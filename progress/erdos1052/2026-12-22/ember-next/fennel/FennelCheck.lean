import EndiveSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def fennelAllowed : ℕ → List ℕ
  | 8 => [16384,16391,16504,16511]
  | 9 => [63623]
  | 10 => [57967]
  | 11 => [17981]
  | 12 => [16384,16391]
  | 13 => [50176,50177,50179,57623,61516,61517,61519,63623,65296,65416]
  | 14 => [18233,18239,18479,18487,37672,37673,37679,38392,38393,50639,57847,63599,63622,63623]
  | 15 => [16450,16451,16480,16481,17981,17987,18463,37660,37661,64547]
  | 16 => [16384,16481,38321,50225,61504,61721,61744,61745]
  | _ => []

def fennelHigh (p : ℕ) : Bool :=
  (List.range 17).all fun i => endiveDigit (endiveDiff (2^(i+1)) (p/2^(16-i)+1))

def fennelY (t n c : ℕ) : ℕ :=
  endiveDiff (2^c*2^t+n/2^(17-t-c)) (2^c*(2^1+1))

def fennelLow (t n : ℕ) : Bool :=
  endiveSuffix (n/2^(17-t)) (fennelY t n 0) &&
    (List.range (18-t)).all fun c => endiveDigit (fennelY t n c)

def fennelTest (p n : ℕ) : Bool :=
  decide ((p+1)^2≤262144*n) || (List.range 9).all fun i =>
    !fennelLow (8+i) n || decide (n∈fennelAllowed (8+i))

def fennelPage (v : ℕ) : Bool :=
  (List.range 16).all fun i =>
    let r := 256+16*v+i
    (!endiveHigh r) || (List.range 256).all fun z =>
      let p := 256*r+z
      (!fennelHigh p) || (fennelTest p (p^2/262144) && fennelTest p (p^2/262144+1))

theorem fennel_page0 : fennelPage 0=true := by decide +kernel

theorem fennel_page1 : fennelPage 1=true := by decide +kernel

theorem fennel_page2 : fennelPage 2=true := by decide +kernel

theorem fennel_page3 : fennelPage 3=true := by decide +kernel

theorem fennel_page4 : fennelPage 4=true := by decide +kernel

theorem fennel_page5 : fennelPage 5=true := by decide +kernel

theorem fennel_page6 : fennelPage 6=true := by decide +kernel

theorem fennel_page7 : fennelPage 7=true := by decide +kernel

theorem fennel_page8 : fennelPage 8=true := by decide +kernel

theorem fennel_page9 : fennelPage 9=true := by decide +kernel

theorem fennel_page10 : fennelPage 10=true := by decide +kernel

theorem fennel_page11 : fennelPage 11=true := by decide +kernel

theorem fennel_page12 : fennelPage 12=true := by decide +kernel

theorem fennel_page13 : fennelPage 13=true := by decide +kernel

theorem fennel_page14 : fennelPage 14=true := by decide +kernel

theorem fennel_page15 : fennelPage 15=true := by decide +kernel

theorem fennel_check (v : ℕ) (size : v<16) : fennelPage v=true := by
  interval_cases v
  · exact fennel_page0
  · exact fennel_page1
  · exact fennel_page2
  · exact fennel_page3
  · exact fennel_page4
  · exact fennel_page5
  · exact fennel_page6
  · exact fennel_page7
  · exact fennel_page8
  · exact fennel_page9
  · exact fennel_page10
  · exact fennel_page11
  · exact fennel_page12
  · exact fennel_page13
  · exact fennel_page14
  · exact fennel_page15

#print axioms fennel_page0
#print axioms fennel_page1
#print axioms fennel_page2
#print axioms fennel_page3
#print axioms fennel_page4
#print axioms fennel_page5
#print axioms fennel_page6
#print axioms fennel_page7
#print axioms fennel_page8
#print axioms fennel_page9
#print axioms fennel_page10
#print axioms fennel_page11
#print axioms fennel_page12
#print axioms fennel_page13
#print axioms fennel_page14
#print axioms fennel_page15
#print axioms fennel_check

end FiveSeedForest
