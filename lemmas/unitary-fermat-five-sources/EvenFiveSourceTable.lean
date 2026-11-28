import EvenFiveCheck000
import EvenFiveCheck012
import EvenFiveCheck024
import EvenFiveCheck036
import EvenFiveCheck048
import EvenFiveCheck060
import EvenFiveCheck072
import EvenFiveCheck084
import EvenFiveCheck096
import EvenFiveCheck108
import EvenFiveCheck120
import EvenFiveCheck132
import EvenFiveCheck144
import EvenFiveCheck156
import EvenFiveCheck168
import EvenFiveCheck180
import EvenFiveCheck192
import EvenFiveCheck204
import EvenFiveCheck216
import EvenFiveCheck228
import EvenFiveCheck240
import EvenFiveCheck252
import EvenFiveCheck264
import EvenFiveCheck276
import EvenFiveCheck288
import EvenFiveCheck300
import EvenFiveCheck312
import EvenFiveCheck324
import EvenFiveCheck336
import EvenFiveCheck348
import EvenFiveCheck360
import EvenFiveCheck372
import EvenFiveCheck384
import EvenFiveCheck396
import EvenFiveCheck408
import EvenFiveCheck420
import EvenFiveCheck432
import EvenFiveCheck444
import EvenFiveCheck456
import EvenFiveCheck468
import EvenFiveCheck480
import EvenFiveCheck492
import EvenFiveCheck504
namespace EvenFiveSource
theorem verified_table (k : ℕ) (hk : k<515) : ∃ c : SourceCheck, c.valid (120*k+19)=true := by
  by_cases h0_515 : k<252
  · by_cases h0_252 : k<120
    · by_cases h0_120 : k<60
      · by_cases h0_60 : k<24
        · by_cases h0_24 : k<12
          · exact block0 k (by omega) (by omega)
          · exact block12 k (by omega) (by omega)
        · by_cases h24_60 : k<36
          · exact block24 k (by omega) (by omega)
          · by_cases h36_60 : k<48
            · exact block36 k (by omega) (by omega)
            · exact block48 k (by omega) (by omega)
      · by_cases h60_120 : k<84
        · by_cases h60_84 : k<72
          · exact block60 k (by omega) (by omega)
          · exact block72 k (by omega) (by omega)
        · by_cases h84_120 : k<96
          · exact block84 k (by omega) (by omega)
          · by_cases h96_120 : k<108
            · exact block96 k (by omega) (by omega)
            · exact block108 k (by omega) (by omega)
    · by_cases h120_252 : k<180
      · by_cases h120_180 : k<144
        · by_cases h120_144 : k<132
          · exact block120 k (by omega) (by omega)
          · exact block132 k (by omega) (by omega)
        · by_cases h144_180 : k<156
          · exact block144 k (by omega) (by omega)
          · by_cases h156_180 : k<168
            · exact block156 k (by omega) (by omega)
            · exact block168 k (by omega) (by omega)
      · by_cases h180_252 : k<216
        · by_cases h180_216 : k<192
          · exact block180 k (by omega) (by omega)
          · by_cases h192_216 : k<204
            · exact block192 k (by omega) (by omega)
            · exact block204 k (by omega) (by omega)
        · by_cases h216_252 : k<228
          · exact block216 k (by omega) (by omega)
          · by_cases h228_252 : k<240
            · exact block228 k (by omega) (by omega)
            · exact block240 k (by omega) (by omega)
  · by_cases h252_515 : k<384
    · by_cases h252_384 : k<312
      · by_cases h252_312 : k<276
        · by_cases h252_276 : k<264
          · exact block252 k (by omega) (by omega)
          · exact block264 k (by omega) (by omega)
        · by_cases h276_312 : k<288
          · exact block276 k (by omega) (by omega)
          · by_cases h288_312 : k<300
            · exact block288 k (by omega) (by omega)
            · exact block300 k (by omega) (by omega)
      · by_cases h312_384 : k<348
        · by_cases h312_348 : k<324
          · exact block312 k (by omega) (by omega)
          · by_cases h324_348 : k<336
            · exact block324 k (by omega) (by omega)
            · exact block336 k (by omega) (by omega)
        · by_cases h348_384 : k<360
          · exact block348 k (by omega) (by omega)
          · by_cases h360_384 : k<372
            · exact block360 k (by omega) (by omega)
            · exact block372 k (by omega) (by omega)
    · by_cases h384_515 : k<444
      · by_cases h384_444 : k<408
        · by_cases h384_408 : k<396
          · exact block384 k (by omega) (by omega)
          · exact block396 k (by omega) (by omega)
        · by_cases h408_444 : k<420
          · exact block408 k (by omega) (by omega)
          · by_cases h420_444 : k<432
            · exact block420 k (by omega) (by omega)
            · exact block432 k (by omega) (by omega)
      · by_cases h444_515 : k<480
        · by_cases h444_480 : k<456
          · exact block444 k (by omega) (by omega)
          · by_cases h456_480 : k<468
            · exact block456 k (by omega) (by omega)
            · exact block468 k (by omega) (by omega)
        · by_cases h480_515 : k<492
          · exact block480 k (by omega) (by omega)
          · by_cases h492_515 : k<504
            · exact block492 k (by omega) (by omega)
            · exact block504 k (by omega) (by omega)

#print axioms verified_table
end EvenFiveSource
