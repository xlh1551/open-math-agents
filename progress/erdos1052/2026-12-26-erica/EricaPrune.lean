import EricaExclude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/- The selector only chooses where to run a necessary prime test.
   Every rejection still requires the actual test to fail. -/
def ercPrime (i a : ℕ) : ℕ :=
  if i < 73 then
    if i < 54 then
      if i < 40 then
        if i < 30 then
          if i < 29 then
            if i = 20 then
              if a = 65280 then 11 else 0
            else 0
          else
            if i = 29 then
              if a = 133758720 then 7 else 0
            else 0
        else
          if i < 32 then
            if i = 30 then
              if a = 16773120 then 11 else 0
            else 0
          else
            if i < 39 then
              if i = 32 then
                if a = 2029056240 then 7 else 0
              else 0
            else
              if i = 39 then
                if a = 4294901760 then 11 else
                if a = 137161668600 then 7 else
                if a = 34241310960 then 11 else 0
              else 0
      else
        if i < 48 then
          if i < 44 then
            if i = 40 then
              if a = 519438397680 then 7 else 0
            else 0
          else
            if i < 47 then
              if i = 44 then
                if a = 8765775606000 then 11 else
                if a = 8795974594800 then 7 else 0
              else 0
            else
              if i = 47 then
                if a = 1099510579200 then 13 else 0
              else 0
        else
          if i < 52 then
            if i = 48 then
              if a = 132976229806320 then 7 else 0
            else 0
          else
            if i < 53 then
              if i = 52 then
                if a = 2244038555136240 then 11 else
                if a = 140707170939120 then 11 else
                if a = 2251769496269040 then 7 else 0
              else 0
            else
              if i = 53 then
                if a = 2251769748848640 then 7 else 0
              else 0
    else
      if i < 67 then
        if i < 62 then
          if i < 56 then
            if i = 54 then
              if a = 4362831821598960 then 11 else 0
            else 0
          else
            if i < 60 then
              if i = 56 then
                if a = 34041914830418160 then 7 else
                if a = 35905101842411760 then 11 else 0
              else 0
            else
              if i = 60 then
                if a = 574473870114877680 then 11 else
                if a = 576452991044874480 then 7 else
                if a = 36021035760414960 then 11 else
                if a = 274578839662817520 then 7 else 0
              else 0
        else
          if i < 64 then
            if i = 62 then
              if a = 1116884946329334000 then 11 else 0
            else 0
          else
            if i < 65 then
              if i = 64 then
                if a = 8714730196587049200 then 7 else
                if a = 9223372006537359600 then 7 else 0
              else 0
            else
              if i = 65 then
                if a = 17361641481138401520 then 17 else
                if a = 9223364340272332800 then 7 else
                if a = 9223364275596226800 then 11 else
                if a = 4458568020276082680 then 13 else 0
              else 0
      else
        if i < 70 then
          if i < 68 then
            if i = 67 then
              if a = 69245087824180408320 then 13 else 0
            else 0
          else
            if i < 69 then
              if i = 68 then
                if a = 147065310749408686320 then 11 else
                if a = 147571965707487867120 then 7 else
                if a = 9221385154666230000 then 11 else
                if a = 147573952559611576320 then 11 else 0
              else 0
            else
              if i = 69 then
                if a = 73568543466456084480 then 13 else 0
              else 0
        else
          if i < 71 then
            if i = 70 then
              if a = 285922546260309504240 then 11 else
              if a = 277277621827629281520 then 11 else 0
            else 0
          else
            if i < 72 then
              if i = 71 then
                if a = 139501110069764812800 then 11 else
                if a = 70325819793353994240 then 13 else 0
              else 0
            else
              if i = 72 then
                if a = 2360674599594554880240 then 17 else
                if a = 2361183233673564057840 then 7 else
                if a = 2353076762075238297840 then 11 else 0
              else 0
  else
    if i < 92 then
      if i < 83 then
        if i < 76 then
          if i < 75 then
            if i = 73 then
              if a = 2361181254552634061040 then 11 else 0
            else 0
          else
            if i = 75 then
              if a = 4574792522518710251760 then 11 else 0
            else 0
        else
          if i < 77 then
            if i = 76 then
              if a = 37778423221116893982960 then 7 else 0
            else 0
          else
            if i < 80 then
              if i = 77 then
                if a = 70983071187873096069360 then 17 else 0
              else 0
            else
              if i = 80 then
                if a = 604462401165474319626480 then 17 else
                if a = 37778931855195903160560 then 11 else
                if a = 602387651091261004247280 then 11 else
                if a = 604462907820432398807280 then 7 else 0
              else 0
      else
        if i < 89 then
          if i < 85 then
            if i = 83 then
              if a = 1171146885764789824450800 then 11 else 0
            else 0
          else
            if i < 88 then
              if i = 85 then
                if a = 18171666224095512593756400 then 17 else 0
              else 0
            else
              if i = 88 then
                if a = 154742504402030694094663920 then 7 else
                if a = 9671406554930151209103600 then 11 else
                if a = 154211238679362817087303920 then 11 else
                if a = 9671406556909336815206400 then 13 else 0
              else 0
        else
          if i < 90 then
            if i = 89 then
              if a = 299813602755786195059405040 then 17 else 0
            else 0
          else
            if i < 91 then
              if i = 90 then
                if a = 299813603262441153138585840 then 11 else 0
              else 0
            else
              if i = 91 then
                if a = 299282337033118318052045040 then 11 else 0
              else 0
    else
      if i < 104 then
        if i < 96 then
          if i < 93 then
            if i = 92 then
              if a = 1179307137034062998667325680 then 11 else
              if a = 2475880078568773667609702640 then 7 else 0
            else 0
          else
            if i < 94 then
              if i = 93 then
                if a = 4651946553368451224001638640 then 17 else 0
              else 0
            else
              if i = 94 then
                if a = 2475348812339450832523161840 then 17 else 0
              else 0
        else
          if i < 97 then
            if i = 96 then
              if a = 39614081256623526956504248560 then 17 else
              if a = 2475880078062118709530521840 then 11 else 0
            else 0
          else
            if i < 100 then
              if i = 97 then
                if a = 76752282435184935203477975280 then 17 else 0
              else 0
            else
              if i = 100 then
                if a = 633825300113606058908083876080 then 7 else 0
              else 0
      else
        if i < 112 then
          if i < 107 then
            if i = 104 then
              if a = 10141204801825326570133357916400 then 17 else 0
            else 0
          else
            if i < 108 then
              if i = 107 then
                if a = 77287072001398630012784848466160 then 7 else 0
              else 0
            else
              if i = 108 then
                if a = 77287072532664859335619935006960 then 7 else
                if a = 162259276829212854749737742561520 then 11 else 0
              else 0
        else
          if i < 113 then
            if i = 112 then
              if a = 2596148429267413305623407896883440 then 7 else 0
            else 0
          else
            if i < 119 then
              if i = 113 then
                if a = 4877884692614621833652200207872240 then 7 else 0
              else 0
            else
              if i = 119 then
                if a = 41538374868278620519602130366034160 then 11 else 0
              else 0

def ercCheck (p i a : ℕ) : Bool :=
  if p=7 then arbPossible 7 i a
  else if p=11 then arbPossible 11 i a
  else if p=13 then arbPossible 13 i a
  else if p=17 then arbPossible 17 i a
  else true

def ercPass (z i a b r : ℕ) : Bool :=
  (!(i == 1) || r == z) && ercNode 22 3 0 0 i a b r && ercCheck (ercPrime i a) i a

def ercTree (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,a,b,r => ercPass z i a b r
  | s+1,i,a,b,r => ercPass z i a b r &&
    (if i<22 then [0,1] else [0]).any fun j => [0,1].any fun c => [0,1].any fun y =>
      ercTree z s (i+1) (a+2^i*c) (b+2^i*y) (r+2^i*j)

theorem erc_check (bad : PoppyBad e d) (p i : ℕ) :
    ercCheck p i ((d-1)%2^i)=true := by
  unfold ercCheck
  rw [arb_possible bad (by decide : Nat.Prime 7) (by decide) (by decide) i,
      arb_possible bad (by decide : Nat.Prime 11) (by decide) (by decide) i,
      arb_possible bad (by decide : Nat.Prime 13) (by decide) (by decide) i,
      arb_possible bad (by decide : Nat.Prime 17) (by decide) (by decide) i]
  simp

#print axioms erc_check

end FiveSeedForest
