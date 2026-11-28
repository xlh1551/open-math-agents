import SevenBorderRanges
import SevenBorder7WordAt0
import SevenBorder7WordAt16
import SevenBorder7WordAt32
import SevenBorder7WordAt48
import SevenBorder7WordAt64
import SevenBorder7WordAt80
import SevenBorder7WordAt96
import SevenBorder7WordAt112
import SevenBorder7WordAt128
import SevenBorder7WordAt144
import SevenBorder7WordAt160
import SevenBorder7WordAt176
import SevenBorder7WordAt192
import SevenBorder7WordAt208
import SevenBorder7WordAt224
import SevenBorder7WordAt240
import SevenBorder7WordAt256
import SevenBorder7QuotientAt0
import SevenBorder7QuotientAt16
import SevenBorder7QuotientAt32
import SevenBorder7QuotientAt48
import SevenBorder7QuotientAt64
import SevenBorder7QuotientAt80
import SevenBorder7QuotientAt96
import SevenBorder7QuotientAt112
import SevenBorder7QuotientAt128
import SevenBorder7QuotientAt144
import SevenBorder7QuotientAt160
import SevenBorder7QuotientAt176
import SevenBorder7QuotientAt192
import SevenBorder7QuotientAt208
import SevenBorder7QuotientAt224
import SevenBorder7ProductAt0
import SevenBorder7ProductAt8
import SevenBorder7ProductAt16
import SevenBorder7ProductAt24
import SevenBorder7ProductAt32
import SevenBorder7ProductAt40
import SevenBorder7ProductAt48
import SevenBorder7ProductAt56
import SevenBorder7ProductAt64
import SevenBorder7ProductAt72
import SevenBorder7ProductAt80
import SevenBorder7ProductAt88
import SevenBorder7ProductAt96
import SevenBorder7ProductAt104
import SevenBorder7ProductAt112
import SevenBorder7ProductAt120
import SevenBorder7ProductAt128
import SevenBorder7ProductAt136
import SevenBorder7ProductAt144
import SevenBorder7ProductAt152
import SevenBorder7ProductAt160
import SevenBorder7ProductAt168
import SevenBorder7ProductAt176
import SevenBorder7ProductAt184
import SevenBorder7ProductAt192
import SevenBorder7ProductAt200
import SevenBorder7ProductAt208
import SevenBorder7ProductAt216
import SevenBorder7ProductAt224
import SevenBorder7ProductAt232
namespace TensorFixedBorder.SevenData7
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem allWord : spanRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 0 262 := (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 0 128 134 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 0 64 64 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 0 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 0 16 16 wordDigits0 wordDigits16) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 32 16 16 wordDigits32 wordDigits48)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 64 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 64 16 16 wordDigits64 wordDigits80) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 96 16 16 wordDigits96 wordDigits112))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 128 64 70 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 128 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 128 16 16 wordDigits128 wordDigits144) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 160 16 16 wordDigits160 wordDigits176)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 192 32 38 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 192 16 16 wordDigits192 wordDigits208) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 224 16 22 wordDigits224 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 238 (word s) = true) 240 16 6 wordDigits240 wordDigits256)))))

theorem allQuotient : spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 0 238 := (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 0 112 126 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 0 48 64 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 0 16 32 quotientDigits0 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 16 16 16 quotientDigits16 quotientDigits32)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 48 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 48 16 16 quotientDigits48 quotientDigits64) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 80 16 16 quotientDigits80 quotientDigits96))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 112 64 62 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 112 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 112 16 16 quotientDigits112 quotientDigits128) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 144 16 16 quotientDigits144 quotientDigits160)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 176 32 30 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 176 16 16 quotientDigits176 quotientDigits192) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 238 (quotient s) = true) 208 16 14 quotientDigits208 quotientDigits224))))

theorem allProduct : spanRange (fun s => productCheck s = true) 0 238 := (mergeRange (fun s => productCheck s = true) 0 120 118 (mergeRange (fun s => productCheck s = true) 0 56 64 (mergeRange (fun s => productCheck s = true) 0 24 32 (mergeRange (fun s => productCheck s = true) 0 8 16 productAt0 (mergeRange (fun s => productCheck s = true) 8 8 8 productAt8 productAt16)) (mergeRange (fun s => productCheck s = true) 24 16 16 (mergeRange (fun s => productCheck s = true) 24 8 8 productAt24 productAt32) (mergeRange (fun s => productCheck s = true) 40 8 8 productAt40 productAt48))) (mergeRange (fun s => productCheck s = true) 56 32 32 (mergeRange (fun s => productCheck s = true) 56 16 16 (mergeRange (fun s => productCheck s = true) 56 8 8 productAt56 productAt64) (mergeRange (fun s => productCheck s = true) 72 8 8 productAt72 productAt80)) (mergeRange (fun s => productCheck s = true) 88 16 16 (mergeRange (fun s => productCheck s = true) 88 8 8 productAt88 productAt96) (mergeRange (fun s => productCheck s = true) 104 8 8 productAt104 productAt112)))) (mergeRange (fun s => productCheck s = true) 120 56 62 (mergeRange (fun s => productCheck s = true) 120 24 32 (mergeRange (fun s => productCheck s = true) 120 8 16 productAt120 (mergeRange (fun s => productCheck s = true) 128 8 8 productAt128 productAt136)) (mergeRange (fun s => productCheck s = true) 144 16 16 (mergeRange (fun s => productCheck s = true) 144 8 8 productAt144 productAt152) (mergeRange (fun s => productCheck s = true) 160 8 8 productAt160 productAt168))) (mergeRange (fun s => productCheck s = true) 176 32 30 (mergeRange (fun s => productCheck s = true) 176 16 16 (mergeRange (fun s => productCheck s = true) 176 8 8 productAt176 productAt184) (mergeRange (fun s => productCheck s = true) 192 8 8 productAt192 productAt200)) (mergeRange (fun s => productCheck s = true) 208 16 14 (mergeRange (fun s => productCheck s = true) 208 8 8 productAt208 productAt216) (mergeRange (fun s => productCheck s = true) 224 8 6 productAt224 productAt232)))))

theorem rect : CriticalTensor.RectBorder 7 7 (7+1) 2 20 7 := by
  apply rect_of_onto points 6 7 20
  · decide +kernel
  · apply onto_of_certificate points 6 7 20 word quotient
    · intro j; change TensorRadix.smallDigits 67108864 32 238 (word j.val) = true
      simpa only [Nat.zero_add] using allWord j
    · intro i; change TensorRadix.smallDigits 67108864 1048576 238 (quotient i.val) = true
      simpa only [Nat.zero_add] using allQuotient i
    · intro i
      have eq : productCheck i.val = true := by simpa only [Nat.zero_add] using allProduct i
      simp only [productCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at eq
      exact eq.1
    · intro i
      have eq : productCheck i.val = true := by simpa only [Nat.zero_add] using allProduct i
      simp only [productCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at eq
      exact eq.2
#print axioms rect
end TensorFixedBorder.SevenData7
