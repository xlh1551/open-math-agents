import SevenBorderRanges
import SevenBorder8WordAt0
import SevenBorder8WordAt16
import SevenBorder8WordAt32
import SevenBorder8WordAt48
import SevenBorder8WordAt64
import SevenBorder8WordAt80
import SevenBorder8WordAt96
import SevenBorder8WordAt112
import SevenBorder8WordAt128
import SevenBorder8WordAt144
import SevenBorder8WordAt160
import SevenBorder8WordAt176
import SevenBorder8WordAt192
import SevenBorder8WordAt208
import SevenBorder8WordAt224
import SevenBorder8WordAt240
import SevenBorder8WordAt256
import SevenBorder8WordAt272
import SevenBorder8QuotientAt0
import SevenBorder8QuotientAt16
import SevenBorder8QuotientAt32
import SevenBorder8QuotientAt48
import SevenBorder8QuotientAt64
import SevenBorder8QuotientAt80
import SevenBorder8QuotientAt96
import SevenBorder8QuotientAt112
import SevenBorder8QuotientAt128
import SevenBorder8QuotientAt144
import SevenBorder8QuotientAt160
import SevenBorder8QuotientAt176
import SevenBorder8QuotientAt192
import SevenBorder8QuotientAt208
import SevenBorder8QuotientAt224
import SevenBorder8QuotientAt240
import SevenBorder8QuotientAt256
import SevenBorder8ProductAt0
import SevenBorder8ProductAt8
import SevenBorder8ProductAt16
import SevenBorder8ProductAt24
import SevenBorder8ProductAt32
import SevenBorder8ProductAt40
import SevenBorder8ProductAt48
import SevenBorder8ProductAt56
import SevenBorder8ProductAt64
import SevenBorder8ProductAt72
import SevenBorder8ProductAt80
import SevenBorder8ProductAt88
import SevenBorder8ProductAt96
import SevenBorder8ProductAt104
import SevenBorder8ProductAt112
import SevenBorder8ProductAt120
import SevenBorder8ProductAt128
import SevenBorder8ProductAt136
import SevenBorder8ProductAt144
import SevenBorder8ProductAt152
import SevenBorder8ProductAt160
import SevenBorder8ProductAt168
import SevenBorder8ProductAt176
import SevenBorder8ProductAt184
import SevenBorder8ProductAt192
import SevenBorder8ProductAt200
import SevenBorder8ProductAt208
import SevenBorder8ProductAt216
import SevenBorder8ProductAt224
import SevenBorder8ProductAt232
import SevenBorder8ProductAt240
import SevenBorder8ProductAt248
import SevenBorder8ProductAt256
import SevenBorder8ProductAt264
namespace TensorFixedBorder.SevenData8
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem allWord : spanRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 0 288 := (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 0 144 144 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 0 64 80 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 0 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 0 16 16 wordDigits0 wordDigits16) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 32 16 16 wordDigits32 wordDigits48)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 64 32 48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 64 16 16 wordDigits64 wordDigits80) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 96 16 32 wordDigits96 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 112 16 16 wordDigits112 wordDigits128)))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 144 64 80 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 144 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 144 16 16 wordDigits144 wordDigits160) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 176 16 16 wordDigits176 wordDigits192)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 208 32 48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 208 16 16 wordDigits208 wordDigits224) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 240 16 32 wordDigits240 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 266 (word s) = true) 256 16 16 wordDigits256 wordDigits272)))))

theorem allQuotient : spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 0 266 := (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 0 128 138 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 0 64 64 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 0 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 0 16 16 quotientDigits0 quotientDigits16) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 32 16 16 quotientDigits32 quotientDigits48)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 64 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 64 16 16 quotientDigits64 quotientDigits80) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 96 16 16 quotientDigits96 quotientDigits112))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 128 64 74 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 128 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 128 16 16 quotientDigits128 quotientDigits144) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 160 16 16 quotientDigits160 quotientDigits176)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 192 32 42 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 192 16 16 quotientDigits192 quotientDigits208) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 224 16 26 quotientDigits224 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 266 (quotient s) = true) 240 16 10 quotientDigits240 quotientDigits256)))))

theorem allProduct : spanRange (fun s => productCheck s = true) 0 266 := (mergeRange (fun s => productCheck s = true) 0 136 130 (mergeRange (fun s => productCheck s = true) 0 64 72 (mergeRange (fun s => productCheck s = true) 0 32 32 (mergeRange (fun s => productCheck s = true) 0 16 16 (mergeRange (fun s => productCheck s = true) 0 8 8 productAt0 productAt8) (mergeRange (fun s => productCheck s = true) 16 8 8 productAt16 productAt24)) (mergeRange (fun s => productCheck s = true) 32 16 16 (mergeRange (fun s => productCheck s = true) 32 8 8 productAt32 productAt40) (mergeRange (fun s => productCheck s = true) 48 8 8 productAt48 productAt56))) (mergeRange (fun s => productCheck s = true) 64 32 40 (mergeRange (fun s => productCheck s = true) 64 16 16 (mergeRange (fun s => productCheck s = true) 64 8 8 productAt64 productAt72) (mergeRange (fun s => productCheck s = true) 80 8 8 productAt80 productAt88)) (mergeRange (fun s => productCheck s = true) 96 16 24 (mergeRange (fun s => productCheck s = true) 96 8 8 productAt96 productAt104) (mergeRange (fun s => productCheck s = true) 112 8 16 productAt112 (mergeRange (fun s => productCheck s = true) 120 8 8 productAt120 productAt128))))) (mergeRange (fun s => productCheck s = true) 136 64 66 (mergeRange (fun s => productCheck s = true) 136 32 32 (mergeRange (fun s => productCheck s = true) 136 16 16 (mergeRange (fun s => productCheck s = true) 136 8 8 productAt136 productAt144) (mergeRange (fun s => productCheck s = true) 152 8 8 productAt152 productAt160)) (mergeRange (fun s => productCheck s = true) 168 16 16 (mergeRange (fun s => productCheck s = true) 168 8 8 productAt168 productAt176) (mergeRange (fun s => productCheck s = true) 184 8 8 productAt184 productAt192))) (mergeRange (fun s => productCheck s = true) 200 32 34 (mergeRange (fun s => productCheck s = true) 200 16 16 (mergeRange (fun s => productCheck s = true) 200 8 8 productAt200 productAt208) (mergeRange (fun s => productCheck s = true) 216 8 8 productAt216 productAt224)) (mergeRange (fun s => productCheck s = true) 232 16 18 (mergeRange (fun s => productCheck s = true) 232 8 8 productAt232 productAt240) (mergeRange (fun s => productCheck s = true) 248 8 10 productAt248 (mergeRange (fun s => productCheck s = true) 256 8 2 productAt256 productAt264))))))

theorem rect : CriticalTensor.RectBorder 7 8 (8+1) 2 23 7 := by
  apply rect_of_onto points 6 8 23
  · decide +kernel
  · apply onto_of_certificate points 6 8 23 word quotient
    · intro j; change TensorRadix.smallDigits 67108864 32 266 (word j.val) = true
      simpa only [Nat.zero_add] using allWord j
    · intro i; change TensorRadix.smallDigits 67108864 1048576 266 (quotient i.val) = true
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
end TensorFixedBorder.SevenData8
