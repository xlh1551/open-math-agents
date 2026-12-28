import Penstemon53G

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf08_t00128_batch : pwlBlock (ppvVector true) (ppvMasks true) [] [false,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by decide +kernel

theorem psf08_t00128 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00128_batch.1

theorem psf08_t00120 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00128_batch.2.1

theorem psf08_t00116 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00128_batch.2.2.1

theorem psf08_t00122 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00128_batch.2.2.2.1

theorem psf08_t00124 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00128_batch.2.2.2.2.1

theorem psf08_t00126 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00128_batch.2.2.2.2.2

theorem psf08_t00118 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by
    apply pwl_block (pnx_nil true)
    decide +kernel

theorem psf08_t00113 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by
    apply pwl_block (pnx_nil true)
    decide +kernel

theorem psf08_t00114 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00112 psf08_t00113

theorem psf08_t00115 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00114 psf08_t00093

theorem psf08_t00117 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00115 psf08_t00116

theorem psf08_t00119 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00117 psf08_t00118

theorem psf08_t00121 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00119 psf08_t00120

theorem psf08_t00123 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00121 psf08_t00122

theorem psf08_t00125 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00123 psf08_t00124

theorem psf08_t00127 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00125 psf08_t00126

theorem psf08_t00129 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00128 psf08_t00127

#print axioms psf08_t00128_batch
#print axioms psf08_t00128
#print axioms psf08_t00120
#print axioms psf08_t00116
#print axioms psf08_t00122
#print axioms psf08_t00124
#print axioms psf08_t00126
#print axioms psf08_t00118
#print axioms psf08_t00113
#print axioms psf08_t00114
#print axioms psf08_t00115
#print axioms psf08_t00117
#print axioms psf08_t00119
#print axioms psf08_t00121
#print axioms psf08_t00123
#print axioms psf08_t00125
#print axioms psf08_t00127
#print axioms psf08_t00129

end FiveSeedForest
