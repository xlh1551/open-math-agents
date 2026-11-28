import SevenBorderRanges
import SevenBorder18WordAt0
import SevenBorder18WordAt16
import SevenBorder18WordAt32
import SevenBorder18WordAt48
import SevenBorder18WordAt64
import SevenBorder18WordAt80
import SevenBorder18WordAt96
import SevenBorder18WordAt112
import SevenBorder18WordAt128
import SevenBorder18WordAt144
import SevenBorder18WordAt160
import SevenBorder18WordAt176
import SevenBorder18WordAt192
import SevenBorder18WordAt208
import SevenBorder18WordAt224
import SevenBorder18WordAt240
import SevenBorder18WordAt256
import SevenBorder18WordAt272
import SevenBorder18WordAt288
import SevenBorder18WordAt304
import SevenBorder18WordAt320
import SevenBorder18WordAt336
import SevenBorder18WordAt352
import SevenBorder18WordAt368
import SevenBorder18WordAt384
import SevenBorder18WordAt400
import SevenBorder18WordAt416
import SevenBorder18WordAt432
import SevenBorder18WordAt448
import SevenBorder18WordAt464
import SevenBorder18WordAt480
import SevenBorder18WordAt496
import SevenBorder18WordAt512
import SevenBorder18WordAt528
import SevenBorder18WordAt544
import SevenBorder18WordAt560
import SevenBorder18QuotientAt0
import SevenBorder18QuotientAt16
import SevenBorder18QuotientAt32
import SevenBorder18QuotientAt48
import SevenBorder18QuotientAt64
import SevenBorder18QuotientAt80
import SevenBorder18QuotientAt96
import SevenBorder18QuotientAt112
import SevenBorder18QuotientAt128
import SevenBorder18QuotientAt144
import SevenBorder18QuotientAt160
import SevenBorder18QuotientAt176
import SevenBorder18QuotientAt192
import SevenBorder18QuotientAt208
import SevenBorder18QuotientAt224
import SevenBorder18QuotientAt240
import SevenBorder18QuotientAt256
import SevenBorder18QuotientAt272
import SevenBorder18QuotientAt288
import SevenBorder18QuotientAt304
import SevenBorder18QuotientAt320
import SevenBorder18QuotientAt336
import SevenBorder18QuotientAt352
import SevenBorder18QuotientAt368
import SevenBorder18QuotientAt384
import SevenBorder18QuotientAt400
import SevenBorder18QuotientAt416
import SevenBorder18QuotientAt432
import SevenBorder18QuotientAt448
import SevenBorder18QuotientAt464
import SevenBorder18QuotientAt480
import SevenBorder18QuotientAt496
import SevenBorder18QuotientAt512
import SevenBorder18QuotientAt528
import SevenBorder18QuotientAt544
import SevenBorder18ProductAt0
import SevenBorder18ProductAt8
import SevenBorder18ProductAt16
import SevenBorder18ProductAt24
import SevenBorder18ProductAt32
import SevenBorder18ProductAt40
import SevenBorder18ProductAt48
import SevenBorder18ProductAt56
import SevenBorder18ProductAt64
import SevenBorder18ProductAt72
import SevenBorder18ProductAt80
import SevenBorder18ProductAt88
import SevenBorder18ProductAt96
import SevenBorder18ProductAt104
import SevenBorder18ProductAt112
import SevenBorder18ProductAt120
import SevenBorder18ProductAt128
import SevenBorder18ProductAt136
import SevenBorder18ProductAt144
import SevenBorder18ProductAt152
import SevenBorder18ProductAt160
import SevenBorder18ProductAt168
import SevenBorder18ProductAt176
import SevenBorder18ProductAt184
import SevenBorder18ProductAt192
import SevenBorder18ProductAt200
import SevenBorder18ProductAt208
import SevenBorder18ProductAt216
import SevenBorder18ProductAt224
import SevenBorder18ProductAt232
import SevenBorder18ProductAt240
import SevenBorder18ProductAt248
import SevenBorder18ProductAt256
import SevenBorder18ProductAt264
import SevenBorder18ProductAt272
import SevenBorder18ProductAt280
import SevenBorder18ProductAt288
import SevenBorder18ProductAt296
import SevenBorder18ProductAt304
import SevenBorder18ProductAt312
import SevenBorder18ProductAt320
import SevenBorder18ProductAt328
import SevenBorder18ProductAt336
import SevenBorder18ProductAt344
import SevenBorder18ProductAt352
import SevenBorder18ProductAt360
import SevenBorder18ProductAt368
import SevenBorder18ProductAt376
import SevenBorder18ProductAt384
import SevenBorder18ProductAt392
import SevenBorder18ProductAt400
import SevenBorder18ProductAt408
import SevenBorder18ProductAt416
import SevenBorder18ProductAt424
import SevenBorder18ProductAt432
import SevenBorder18ProductAt440
import SevenBorder18ProductAt448
import SevenBorder18ProductAt456
import SevenBorder18ProductAt464
import SevenBorder18ProductAt472
import SevenBorder18ProductAt480
import SevenBorder18ProductAt488
import SevenBorder18ProductAt496
import SevenBorder18ProductAt504
import SevenBorder18ProductAt512
import SevenBorder18ProductAt520
import SevenBorder18ProductAt528
import SevenBorder18ProductAt536
import SevenBorder18ProductAt544
namespace TensorFixedBorder.SevenData18
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem allWord : spanRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 0 564 := (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 0 288 276 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 0 144 144 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 0 64 80 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 0 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 0 16 16 wordDigits0 wordDigits16) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 32 16 16 wordDigits32 wordDigits48)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 64 32 48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 64 16 16 wordDigits64 wordDigits80) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 96 16 32 wordDigits96 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 112 16 16 wordDigits112 wordDigits128)))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 144 64 80 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 144 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 144 16 16 wordDigits144 wordDigits160) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 176 16 16 wordDigits176 wordDigits192)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 208 32 48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 208 16 16 wordDigits208 wordDigits224) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 240 16 32 wordDigits240 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 256 16 16 wordDigits256 wordDigits272))))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 288 144 132 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 288 64 80 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 288 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 288 16 16 wordDigits288 wordDigits304) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 320 16 16 wordDigits320 wordDigits336)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 352 32 48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 352 16 16 wordDigits352 wordDigits368) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 384 16 32 wordDigits384 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 400 16 16 wordDigits400 wordDigits416)))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 432 64 68 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 432 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 432 16 16 wordDigits432 wordDigits448) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 464 16 16 wordDigits464 wordDigits480)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 496 32 36 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 496 16 16 wordDigits496 wordDigits512) (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 528 16 20 wordDigits528 (mergeRange (fun s => TensorRadix.smallDigits 67108864 32 546 (word s) = true) 544 16 4 wordDigits544 wordDigits560))))))

theorem allQuotient : spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 0 546 := (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 0 272 274 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 0 128 144 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 0 64 64 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 0 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 0 16 16 quotientDigits0 quotientDigits16) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 32 16 16 quotientDigits32 quotientDigits48)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 64 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 64 16 16 quotientDigits64 quotientDigits80) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 96 16 16 quotientDigits96 quotientDigits112))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 128 64 80 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 128 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 128 16 16 quotientDigits128 quotientDigits144) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 160 16 16 quotientDigits160 quotientDigits176)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 192 32 48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 192 16 16 quotientDigits192 quotientDigits208) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 224 16 32 quotientDigits224 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 240 16 16 quotientDigits240 quotientDigits256))))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 272 144 130 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 272 64 80 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 272 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 272 16 16 quotientDigits272 quotientDigits288) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 304 16 16 quotientDigits304 quotientDigits320)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 336 32 48 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 336 16 16 quotientDigits336 quotientDigits352) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 368 16 32 quotientDigits368 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 384 16 16 quotientDigits384 quotientDigits400)))) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 416 64 66 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 416 32 32 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 416 16 16 quotientDigits416 quotientDigits432) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 448 16 16 quotientDigits448 quotientDigits464)) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 480 32 34 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 480 16 16 quotientDigits480 quotientDigits496) (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 512 16 18 quotientDigits512 (mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 546 (quotient s) = true) 528 16 2 quotientDigits528 quotientDigits544))))))

theorem allProduct : spanRange (fun s => productCheck s = true) 0 546 := (mergeRange (fun s => productCheck s = true) 0 272 274 (mergeRange (fun s => productCheck s = true) 0 136 136 (mergeRange (fun s => productCheck s = true) 0 64 72 (mergeRange (fun s => productCheck s = true) 0 32 32 (mergeRange (fun s => productCheck s = true) 0 16 16 (mergeRange (fun s => productCheck s = true) 0 8 8 productAt0 productAt8) (mergeRange (fun s => productCheck s = true) 16 8 8 productAt16 productAt24)) (mergeRange (fun s => productCheck s = true) 32 16 16 (mergeRange (fun s => productCheck s = true) 32 8 8 productAt32 productAt40) (mergeRange (fun s => productCheck s = true) 48 8 8 productAt48 productAt56))) (mergeRange (fun s => productCheck s = true) 64 32 40 (mergeRange (fun s => productCheck s = true) 64 16 16 (mergeRange (fun s => productCheck s = true) 64 8 8 productAt64 productAt72) (mergeRange (fun s => productCheck s = true) 80 8 8 productAt80 productAt88)) (mergeRange (fun s => productCheck s = true) 96 16 24 (mergeRange (fun s => productCheck s = true) 96 8 8 productAt96 productAt104) (mergeRange (fun s => productCheck s = true) 112 8 16 productAt112 (mergeRange (fun s => productCheck s = true) 120 8 8 productAt120 productAt128))))) (mergeRange (fun s => productCheck s = true) 136 64 72 (mergeRange (fun s => productCheck s = true) 136 32 32 (mergeRange (fun s => productCheck s = true) 136 16 16 (mergeRange (fun s => productCheck s = true) 136 8 8 productAt136 productAt144) (mergeRange (fun s => productCheck s = true) 152 8 8 productAt152 productAt160)) (mergeRange (fun s => productCheck s = true) 168 16 16 (mergeRange (fun s => productCheck s = true) 168 8 8 productAt168 productAt176) (mergeRange (fun s => productCheck s = true) 184 8 8 productAt184 productAt192))) (mergeRange (fun s => productCheck s = true) 200 32 40 (mergeRange (fun s => productCheck s = true) 200 16 16 (mergeRange (fun s => productCheck s = true) 200 8 8 productAt200 productAt208) (mergeRange (fun s => productCheck s = true) 216 8 8 productAt216 productAt224)) (mergeRange (fun s => productCheck s = true) 232 16 24 (mergeRange (fun s => productCheck s = true) 232 8 8 productAt232 productAt240) (mergeRange (fun s => productCheck s = true) 248 8 16 productAt248 (mergeRange (fun s => productCheck s = true) 256 8 8 productAt256 productAt264)))))) (mergeRange (fun s => productCheck s = true) 272 136 138 (mergeRange (fun s => productCheck s = true) 272 64 72 (mergeRange (fun s => productCheck s = true) 272 32 32 (mergeRange (fun s => productCheck s = true) 272 16 16 (mergeRange (fun s => productCheck s = true) 272 8 8 productAt272 productAt280) (mergeRange (fun s => productCheck s = true) 288 8 8 productAt288 productAt296)) (mergeRange (fun s => productCheck s = true) 304 16 16 (mergeRange (fun s => productCheck s = true) 304 8 8 productAt304 productAt312) (mergeRange (fun s => productCheck s = true) 320 8 8 productAt320 productAt328))) (mergeRange (fun s => productCheck s = true) 336 32 40 (mergeRange (fun s => productCheck s = true) 336 16 16 (mergeRange (fun s => productCheck s = true) 336 8 8 productAt336 productAt344) (mergeRange (fun s => productCheck s = true) 352 8 8 productAt352 productAt360)) (mergeRange (fun s => productCheck s = true) 368 16 24 (mergeRange (fun s => productCheck s = true) 368 8 8 productAt368 productAt376) (mergeRange (fun s => productCheck s = true) 384 8 16 productAt384 (mergeRange (fun s => productCheck s = true) 392 8 8 productAt392 productAt400))))) (mergeRange (fun s => productCheck s = true) 408 72 66 (mergeRange (fun s => productCheck s = true) 408 32 40 (mergeRange (fun s => productCheck s = true) 408 16 16 (mergeRange (fun s => productCheck s = true) 408 8 8 productAt408 productAt416) (mergeRange (fun s => productCheck s = true) 424 8 8 productAt424 productAt432)) (mergeRange (fun s => productCheck s = true) 440 16 24 (mergeRange (fun s => productCheck s = true) 440 8 8 productAt440 productAt448) (mergeRange (fun s => productCheck s = true) 456 8 16 productAt456 (mergeRange (fun s => productCheck s = true) 464 8 8 productAt464 productAt472)))) (mergeRange (fun s => productCheck s = true) 480 32 34 (mergeRange (fun s => productCheck s = true) 480 16 16 (mergeRange (fun s => productCheck s = true) 480 8 8 productAt480 productAt488) (mergeRange (fun s => productCheck s = true) 496 8 8 productAt496 productAt504)) (mergeRange (fun s => productCheck s = true) 512 16 18 (mergeRange (fun s => productCheck s = true) 512 8 8 productAt512 productAt520) (mergeRange (fun s => productCheck s = true) 528 8 10 productAt528 (mergeRange (fun s => productCheck s = true) 536 8 2 productAt536 productAt544)))))))

theorem rect : CriticalTensor.RectBorder 7 18 (18+1) 2 57 7 := by
  apply rect_of_onto points 6 18 57
  · decide +kernel
  · apply onto_of_certificate points 6 18 57 word quotient
    · intro j; change TensorRadix.smallDigits 67108864 32 546 (word j.val) = true
      simpa only [Nat.zero_add] using allWord j
    · intro i; change TensorRadix.smallDigits 67108864 1048576 546 (quotient i.val) = true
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
end TensorFixedBorder.SevenData18
