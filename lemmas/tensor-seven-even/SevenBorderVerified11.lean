import SevenBorderRanges
import SevenBorder11WordAt0
import SevenBorder11WordAt16
import SevenBorder11WordAt32
import SevenBorder11WordAt48
import SevenBorder11WordAt64
import SevenBorder11WordAt80
import SevenBorder11WordAt96
import SevenBorder11WordAt112
import SevenBorder11WordAt128
import SevenBorder11WordAt144
import SevenBorder11WordAt160
import SevenBorder11WordAt176
import SevenBorder11WordAt192
import SevenBorder11WordAt208
import SevenBorder11WordAt224
import SevenBorder11WordAt240
import SevenBorder11WordAt256
import SevenBorder11WordAt272
import SevenBorder11WordAt288
import SevenBorder11WordAt304
import SevenBorder11WordAt320
import SevenBorder11WordAt336
import SevenBorder11WordAt352
import SevenBorder11WordAt368
import SevenBorder11QuotientAt0
import SevenBorder11QuotientAt16
import SevenBorder11QuotientAt32
import SevenBorder11QuotientAt48
import SevenBorder11QuotientAt64
import SevenBorder11QuotientAt80
import SevenBorder11QuotientAt96
import SevenBorder11QuotientAt112
import SevenBorder11QuotientAt128
import SevenBorder11QuotientAt144
import SevenBorder11QuotientAt160
import SevenBorder11QuotientAt176
import SevenBorder11QuotientAt192
import SevenBorder11QuotientAt208
import SevenBorder11QuotientAt224
import SevenBorder11QuotientAt240
import SevenBorder11QuotientAt256
import SevenBorder11QuotientAt272
import SevenBorder11QuotientAt288
import SevenBorder11QuotientAt304
import SevenBorder11QuotientAt320
import SevenBorder11QuotientAt336
import SevenBorder11ProductAt0
import SevenBorder11ProductAt8
import SevenBorder11ProductAt16
import SevenBorder11ProductAt24
import SevenBorder11ProductAt32
import SevenBorder11ProductAt40
import SevenBorder11ProductAt48
import SevenBorder11ProductAt56
import SevenBorder11ProductAt64
import SevenBorder11ProductAt72
import SevenBorder11ProductAt80
import SevenBorder11ProductAt88
import SevenBorder11ProductAt96
import SevenBorder11ProductAt104
import SevenBorder11ProductAt112
import SevenBorder11ProductAt120
import SevenBorder11ProductAt128
import SevenBorder11ProductAt136
import SevenBorder11ProductAt144
import SevenBorder11ProductAt152
import SevenBorder11ProductAt160
import SevenBorder11ProductAt168
import SevenBorder11ProductAt176
import SevenBorder11ProductAt184
import SevenBorder11ProductAt192
import SevenBorder11ProductAt200
import SevenBorder11ProductAt208
import SevenBorder11ProductAt216
import SevenBorder11ProductAt224
import SevenBorder11ProductAt232
import SevenBorder11ProductAt240
import SevenBorder11ProductAt248
import SevenBorder11ProductAt256
import SevenBorder11ProductAt264
import SevenBorder11ProductAt272
import SevenBorder11ProductAt280
import SevenBorder11ProductAt288
import SevenBorder11ProductAt296
import SevenBorder11ProductAt304
import SevenBorder11ProductAt312
import SevenBorder11ProductAt320
import SevenBorder11ProductAt328
import SevenBorder11ProductAt336
import SevenBorder11ProductAt344
namespace TensorFixedBorder.SevenData11
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem allWord : spanRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 0 370 := (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 0 192 178 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 0 96 96 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 0 48 48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 0 16 32 wordDigits0 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 16 16 16 wordDigits16 wordDigits32)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 48 16 32 wordDigits48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 64 16 16 wordDigits64 wordDigits80))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 96 48 48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 96 16 32 wordDigits96 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 112 16 16 wordDigits112 wordDigits128)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 144 16 32 wordDigits144 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 160 16 16 wordDigits160 wordDigits176)))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 192 96 82 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 192 48 48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 192 16 32 wordDigits192 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 208 16 16 wordDigits208 wordDigits224)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 240 16 32 wordDigits240 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 256 16 16 wordDigits256 wordDigits272))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 288 48 34 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 288 16 32 wordDigits288 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 304 16 16 wordDigits304 wordDigits320)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 336 16 18 wordDigits336 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 350 (word s) = true) 352 16 2 wordDigits352 wordDigits368)))))

theorem allQuotient : spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 0 350 := (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 0 176 174 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 0 80 96 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 0 32 48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 0 16 16 quotientDigits0 quotientDigits16) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 32 16 32 quotientDigits32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 48 16 16 quotientDigits48 quotientDigits64))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 80 48 48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 80 16 32 quotientDigits80 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 96 16 16 quotientDigits96 quotientDigits112)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 128 16 32 quotientDigits128 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 144 16 16 quotientDigits144 quotientDigits160)))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 176 80 94 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 176 32 48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 176 16 16 quotientDigits176 quotientDigits192) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 208 16 32 quotientDigits208 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 224 16 16 quotientDigits224 quotientDigits240))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 256 48 46 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 256 16 32 quotientDigits256 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 272 16 16 quotientDigits272 quotientDigits288)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 304 16 30 quotientDigits304 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 350 (quotient s) = true) 320 16 14 quotientDigits320 quotientDigits336)))))

theorem allProduct : spanRange (fun s => productCheck s = true) 0 350 := (mergeRange (fun s => productCheck s = true) 0 176 174 (mergeRange (fun s => productCheck s = true) 0 88 88 (mergeRange (fun s => productCheck s = true) 0 40 48 (mergeRange (fun s => productCheck s = true) 0 16 24 (mergeRange (fun s => productCheck s = true) 0 8 8 productAt0 productAt8) (mergeRange (fun s => productCheck s = true) 16 8 16 productAt16 (mergeRange (fun s => productCheck s = true) 24 8 8 productAt24 productAt32))) (mergeRange (fun s => productCheck s = true) 40 24 24 (mergeRange (fun s => productCheck s = true) 40 8 16 productAt40 (mergeRange (fun s => productCheck s = true) 48 8 8 productAt48 productAt56)) (mergeRange (fun s => productCheck s = true) 64 8 16 productAt64 (mergeRange (fun s => productCheck s = true) 72 8 8 productAt72 productAt80)))) (mergeRange (fun s => productCheck s = true) 88 40 48 (mergeRange (fun s => productCheck s = true) 88 16 24 (mergeRange (fun s => productCheck s = true) 88 8 8 productAt88 productAt96) (mergeRange (fun s => productCheck s = true) 104 8 16 productAt104 (mergeRange (fun s => productCheck s = true) 112 8 8 productAt112 productAt120))) (mergeRange (fun s => productCheck s = true) 128 24 24 (mergeRange (fun s => productCheck s = true) 128 8 16 productAt128 (mergeRange (fun s => productCheck s = true) 136 8 8 productAt136 productAt144)) (mergeRange (fun s => productCheck s = true) 152 8 16 productAt152 (mergeRange (fun s => productCheck s = true) 160 8 8 productAt160 productAt168))))) (mergeRange (fun s => productCheck s = true) 176 88 86 (mergeRange (fun s => productCheck s = true) 176 40 48 (mergeRange (fun s => productCheck s = true) 176 16 24 (mergeRange (fun s => productCheck s = true) 176 8 8 productAt176 productAt184) (mergeRange (fun s => productCheck s = true) 192 8 16 productAt192 (mergeRange (fun s => productCheck s = true) 200 8 8 productAt200 productAt208))) (mergeRange (fun s => productCheck s = true) 216 24 24 (mergeRange (fun s => productCheck s = true) 216 8 16 productAt216 (mergeRange (fun s => productCheck s = true) 224 8 8 productAt224 productAt232)) (mergeRange (fun s => productCheck s = true) 240 8 16 productAt240 (mergeRange (fun s => productCheck s = true) 248 8 8 productAt248 productAt256)))) (mergeRange (fun s => productCheck s = true) 264 40 46 (mergeRange (fun s => productCheck s = true) 264 16 24 (mergeRange (fun s => productCheck s = true) 264 8 8 productAt264 productAt272) (mergeRange (fun s => productCheck s = true) 280 8 16 productAt280 (mergeRange (fun s => productCheck s = true) 288 8 8 productAt288 productAt296))) (mergeRange (fun s => productCheck s = true) 304 24 22 (mergeRange (fun s => productCheck s = true) 304 8 16 productAt304 (mergeRange (fun s => productCheck s = true) 312 8 8 productAt312 productAt320)) (mergeRange (fun s => productCheck s = true) 328 8 14 productAt328 (mergeRange (fun s => productCheck s = true) 336 8 6 productAt336 productAt344))))))

theorem rect : CriticalTensor.RectBorder 7 11 (11+1) 2 33 7 := by
  apply rect_of_onto points 6 11 33
  · decide +kernel
  · apply onto_of_certificate points 6 11 33 word quotient
    · intro j; change TensorRadix.smallDigits 67108864 32 350 (word j.val) = true
      simpa only [Nat.zero_add] using allWord j
    · intro i; change TensorRadix.smallDigits 67108864 1048576 350 (quotient i.val) = true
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
end TensorFixedBorder.SevenData11
