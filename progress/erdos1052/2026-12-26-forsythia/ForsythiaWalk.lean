import ForsythiaBits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/- A nonzero value only requests an explicit prime test at this suffix. -/
def frsPrime (i a : ℕ) : ℕ :=
  if i < 77 then
    if i < 59 then
      if i < 40 then
        if i < 30 then
          if i < 24 then
            if i = 20 then
              if a = 65280 then 11 else 0
            else 0
          else
            if i < 29 then
              if i = 24 then
                if a = 7926000 then 7 else 0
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
                if a = 34241310960 then 11 else
                if a = 137161668600 then 7 else 0
              else 0
      else
        if i < 52 then
          if i < 44 then
            if i = 40 then
              if a = 519438397680 then 7 else 0
            else 0
          else
            if i < 48 then
              if i = 44 then
                if a = 549637386480 then 11 else
                if a = 8765775606000 then 11 else
                if a = 8795974594800 then 7 else 0
              else 0
            else
              if i = 48 then
                if a = 132976229806320 then 7 else 0
              else 0
        else
          if i < 56 then
            if i < 54 then
              if i = 52 then
                if a = 140707170939120 then 11 else
                if a = 2244038555136240 then 11 else
                if a = 2251769496269040 then 7 else 0
              else 0
            else
              if i = 54 then
                if a = 4362831821598960 then 11 else 0
              else 0
          else
            if i < 57 then
              if i = 56 then
                if a = 34041914830418160 then 7 else
                if a = 35905101842411760 then 11 else 0
              else 0
            else
              if i = 57 then
                if a = 2251799696240640 then 11 else
                if a = 36028766701547760 then 11 else 0
              else 0
    else
      if i < 69 then
        if i < 64 then
          if i < 60 then
            if i = 59 then
              if a = 274571108721684720 then 7 else 0
            else 0
          else
            if i < 62 then
              if i = 60 then
                if a = 36021035760414960 then 11 else
                if a = 274578839662817520 then 7 else
                if a = 574473870114877680 then 11 else
                if a = 576452991044874480 then 7 else 0
              else 0
            else
              if i = 62 then
                if a = 1116884946329334000 then 11 else 0
              else 0
        else
          if i < 67 then
            if i < 65 then
              if i = 64 then
                if a = 8714730196587049200 then 7 else
                if a = 9223372006537359600 then 7 else 0
              else 0
            else
              if i = 65 then
                if a = 4458568020276082680 then 13 else
                if a = 9223364275596226800 then 11 else
                if a = 17361641481138401520 then 17 else 0
              else 0
          else
            if i < 68 then
              if i = 67 then
                if a = 17870283291088711920 then 11 else
                if a = 69245087824180408320 then 13 else 0
              else 0
            else
              if i = 68 then
                if a = 9221385154666230000 then 11 else
                if a = 147065310749408686320 then 11 else
                if a = 147571965707487867120 then 7 else 0
              else 0
      else
        if i < 72 then
          if i < 70 then
            if i = 69 then
              if a = 73568543466456084480 then 13 else 0
            else 0
          else
            if i < 71 then
              if i = 70 then
                if a = 277277621827629281520 then 11 else
                if a = 285922546260309504240 then 11 else 0
              else 0
            else
              if i = 71 then
                if a = 70325819793353994240 then 13 else
                if a = 139501110069764812800 then 11 else 0
              else 0
        else
          if i < 75 then
            if i < 73 then
              if i = 72 then
                if a = 1177130464215927091200 then 7 else
                if a = 2353076762075238297840 then 11 else
                if a = 2360674599594554880240 then 17 else
                if a = 2361183233673564057840 then 7 else 0
              else 0
            else
              if i = 73 then
                if a = 2361181254552634061040 then 11 else 0
              else 0
          else
            if i < 76 then
              if i = 75 then
                if a = 4574792522518710251760 then 11 else
                if a = 8992857533481176002560 then 7 else 0
              else 0
            else
              if i = 76 then
                if a = 37778423221116893982960 then 7 else 0
              else 0
  else
    if i < 97 then
      if i < 89 then
        if i < 83 then
          if i < 80 then
            if i = 77 then
              if a = 36594879085738266193920 then 13 else
              if a = 70983071187873096069360 then 17 else 0
            else 0
          else
            if i < 82 then
              if i = 80 then
                if a = 37778931855195903160560 then 11 else
                if a = 575685989044566428283120 then 17 else
                if a = 602387651091261004247280 then 11 else
                if a = 604462401165474319626480 then 17 else
                if a = 604462907820432398807280 then 7 else 0
              else 0
            else
              if i = 82 then
                if a = 1171146887743910754447600 then 11 else 0
              else 0
        else
          if i < 85 then
            if i < 84 then
              if i = 83 then
                if a = 1169071629035618429890800 then 11 else
                if a = 1171146885764789824450800 then 11 else 0
              else 0
            else
              if i = 84 then
                if a = 9671406556909272139100400 then 7 else 0
              else 0
          else
            if i < 88 then
              if i = 85 then
                if a = 9140140325607316122562800 then 7 else
                if a = 18171666224095512593756400 then 17 else 0
              else 0
            else
              if i = 88 then
                if a = 9671406554930151209103600 then 11 else
                if a = 154211238679362817087303920 then 11 else
                if a = 154742504402030694094663920 then 7 else 0
              else 0
      else
        if i < 92 then
          if i < 90 then
            if i = 89 then
              if a = 299813602755786195059405040 then 17 else 0
            else 0
          else
            if i < 91 then
              if i = 90 then
                if a = 299813603262441153138585840 then 11 else
                if a = 589955799463297196988887280 then 17 else
                if a = 589955799969952155068068080 then 7 else
                if a = 617156630913260432428953840 then 11 else 0
              else 0
            else
              if i = 91 then
                if a = 154742504908685652173844720 then 11 else
                if a = 299282337033118318052045040 then 11 else 0
              else 0
        else
          if i < 94 then
            if i < 93 then
              if i = 92 then
                if a = 1179307137034062998667325680 then 11 else
                if a = 2475880078568773667609702640 then 7 else 0
              else 0
            else
              if i = 93 then
                if a = 4651946553368451224001638640 then 17 else 0
              else 0
          else
            if i < 96 then
              if i = 94 then
                if a = 2475348812339450832523161840 then 17 else 0
              else 0
            else
              if i = 96 then
                if a = 2475880078062118709530521840 then 11 else
                if a = 39614081256623526956504248560 then 17 else 0
              else 0
    else
      if i < 112 then
        if i < 104 then
          if i < 98 then
            if i = 97 then
              if a = 39613549990900859079496888560 then 7 else
              if a = 76752282435184935203477975280 then 17 else 0
            else 0
          else
            if i < 100 then
              if i = 98 then
                if a = 76751751169462267326470615280 then 7 else 0
              else 0
            else
              if i = 100 then
                if a = 633825300113606058908083876080 then 7 else
                if a = 633825300114112713866163056880 then 11 else 0
              else 0
        else
          if i < 108 then
            if i < 107 then
              if i = 104 then
                if a = 10141204801825326570133357916400 then 17 else 0
              else 0
            else
              if i = 107 then
                if a = 77287072001398630012784848466160 then 7 else 0
              else 0
          else
            if i < 110 then
              if i = 108 then
                if a = 77287072532664859335619935006960 then 7 else
                if a = 162259276829212854749737742561520 then 11 else 0
              else 0
            else
              if i = 110 then
                if a = 627566257141323818475729290592240 then 17 else 0
              else 0
      else
        if i < 121 then
          if i < 113 then
            if i = 112 then
              if a = 2474335129401732393228292152422640 then 7 else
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
        else
          if i < 129 then
            if i < 122 then
              if i = 121 then
                if a = 1251342354466321580511182979842768880 then 17 else 0
              else 0
            else
              if i = 122 then
                if a = 2497493600514680211358502098855591920 then 17 else 0
              else 0
          else
            if i < 133 then
              if i = 129 then
                if a = 340204481279619869170981983351330635760 then 17 else 0
              else 0
            else
              if i = 133 then
                if a = 5444439985093696821121601094827853807600 then 11 else 0
              else 0

def frsNode (w ρ C B i a b N : ℕ) : Bool :=
  let M := 2^i
  (((a+1)*b+2)%M == ((a+1)*N)%M) &&
    (decide (3 < i) || a == 0) && lavDigit M a && vscDigit (B+9) M b &&
    (if i<w then vscDigit (C+9) M (M-1-N)
     else if i=w then decide (0<N) && N%15 == ρ else true) &&
    ercCheck (frsPrime i a) i a

def frsWalk (w ρ C B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,a,b,N => frsNode w ρ C B i a b N
  | s+1,i,a,b,N => frsNode w ρ C B i a b N &&
    (frsBits w i N).any fun z => [0,1].any fun c => [0,1].any fun y =>
      frsWalk w ρ C B s (i+1) (a+2^i*c) (b+2^i*y) (N+2^i*z)

theorem frs_node (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t) (low : jsnBottom q m t=2^(t-2)+r)
    (sum : pavC d (t-1)+(r+1)=2^(t-1))
    (dep : w+2≤t-1) (lo : 0<r) (hi : r<2^w) (le : i≤302) :
    frsNode w (r%15) (pavC d (t-1)%15) (pavY d m t%15)
      i ((d-1)%2^i) (pavY d m t%2^i) (jsnBottom q m t%2^i)=true := by
  have mt : t≤m := by have := H.offset;have := H.ou;omega
  have legal := H.band.legal
  have dv := lav_digit (M:=2^i) (nerine_fifteen legal) (nerine_prefix legal i)
  have base : 3 < i ∨ (d-1)%2^i=0 := by
    by_cases large : 3 < i
    · exact Or.inl large
    have eight := H.eight
    have div : 2^3∣d-1 := by omega
    exact Or.inr (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (by omega : i≤3)).trans div))
  simp only [frsNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨⟨⟨⟨frs_mod bad H tp le,base⟩,dv⟩,erc_low H i⟩,?_⟩,erc_check bad _ _⟩
  split
  · rw [frs_low low (by omega : i≤t-2)]
    exact erc_high bad H mt sum (by omega)
  split
  next eq =>
    subst i
    rw [frs_low low (by omega : w≤t-2),Nat.mod_eq_of_lt hi]
    simp [lo]
  rfl

#print axioms frs_node

end FiveSeedForest
