import CalendulaMod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem calendula_example_residue : (2:ℤ)^(565597843/2:ℕ) ≡ -343 [ZMOD 565597843] := by
  have h0 : 2^0 ≡ 1 [MOD 565597843] := by decide
  have h1 : 2^1 ≡ 2 [MOD 565597843] := calendula_bit (i:=1) h0 (by decide) (by decide)
  have h2 : 2^2 ≡ 4 [MOD 565597843] := calendula_bit (i:=0) h1 (by decide) (by decide)
  have h3 : 2^4 ≡ 16 [MOD 565597843] := calendula_bit (i:=0) h2 (by decide) (by decide)
  have h4 : 2^8 ≡ 256 [MOD 565597843] := calendula_bit (i:=0) h3 (by decide) (by decide)
  have h5 : 2^16 ≡ 65536 [MOD 565597843] := calendula_bit (i:=0) h4 (by decide) (by decide)
  have h6 : 2^33 ≡ 105966947 [MOD 565597843] := calendula_bit (i:=1) h5 (by decide) (by decide)
  have h7 : 2^67 ≡ 38615470 [MOD 565597843] := calendula_bit (i:=1) h6 (by decide) (by decide)
  have h8 : 2^134 ≡ 492480997 [MOD 565597843] := calendula_bit (i:=0) h7 (by decide) (by decide)
  have h9 : 2^269 ≡ 439824825 [MOD 565597843] := calendula_bit (i:=1) h8 (by decide) (by decide)
  have h10 : 2^539 ≡ 100422084 [MOD 565597843] := calendula_bit (i:=1) h9 (by decide) (by decide)
  have h11 : 2^1078 ≡ 119756974 [MOD 565597843] := calendula_bit (i:=0) h10 (by decide) (by decide)
  have h12 : 2^2157 ≡ 201966190 [MOD 565597843] := calendula_bit (i:=1) h11 (by decide) (by decide)
  have h13 : 2^4315 ≡ 226729176 [MOD 565597843] := calendula_bit (i:=1) h12 (by decide) (by decide)
  have h14 : 2^8630 ≡ 279292246 [MOD 565597843] := calendula_bit (i:=0) h13 (by decide) (by decide)
  have h15 : 2^17260 ≡ 251757098 [MOD 565597843] := calendula_bit (i:=0) h14 (by decide) (by decide)
  have h16 : 2^34521 ≡ 84863176 [MOD 565597843] := calendula_bit (i:=1) h15 (by decide) (by decide)
  have h17 : 2^69042 ≡ 174692290 [MOD 565597843] := calendula_bit (i:=0) h16 (by decide) (by decide)
  have h18 : 2^138085 ≡ 199463572 [MOD 565597843] := calendula_bit (i:=1) h17 (by decide) (by decide)
  have h19 : 2^276170 ≡ 400343289 [MOD 565597843] := calendula_bit (i:=0) h18 (by decide) (by decide)
  have h20 : 2^552341 ≡ 254680177 [MOD 565597843] := calendula_bit (i:=1) h19 (by decide) (by decide)
  have h21 : 2^1104683 ≡ 6764246 [MOD 565597843] := calendula_bit (i:=1) h20 (by decide) (by decide)
  have h22 : 2^2209366 ≡ 420841188 [MOD 565597843] := calendula_bit (i:=0) h21 (by decide) (by decide)
  have h23 : 2^4418733 ≡ 523528196 [MOD 565597843] := calendula_bit (i:=1) h22 (by decide) (by decide)
  have h24 : 2^8837466 ≡ 2737241 [MOD 565597843] := calendula_bit (i:=0) h23 (by decide) (by decide)
  have h25 : 2^17674932 ≡ 13665860 [MOD 565597843] := calendula_bit (i:=0) h24 (by decide) (by decide)
  have h26 : 2^35349865 ≡ 258725331 [MOD 565597843] := calendula_bit (i:=1) h25 (by decide) (by decide)
  have h27 : 2^70699730 ≡ 333522573 [MOD 565597843] := calendula_bit (i:=0) h26 (by decide) (by decide)
  have h28 : 2^141399460 ≡ 211825517 [MOD 565597843] := calendula_bit (i:=0) h27 (by decide) (by decide)
  have h29 : 2^282798921 ≡ 565597500 [MOD 565597843] := calendula_bit (i:=1) h28 (by decide) (by decide)
  exact calendula_signed h29 (by decide) (by decide)

theorem calendula_example (D : Data n S) (free : CamelliaFree n S d)
    (exp : padicValNat 2 n=565597843) (width : 282798907 ≤ bayWidth d) :
    4*bayHeight d+29 ≤ 565597843+15 := by
  have res : (2:ℤ)^(padicValNat 2 n/2) ≡ -343 [ZMOD padicValNat 2 n] := by
    rw [exp]
    exact calendula_example_residue
  have edge := calendula_height D free res (by decide) (by decide)
  have log : Nat.log 2 565597843=29 := by decide
  rw [exp] at edge
  simp only [log] at edge
  exact edge (by omega) (Or.inl (by decide))

#print axioms calendula_example_residue
#print axioms calendula_example

end FiveSeedForest
