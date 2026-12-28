import Ranunculus53M004

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03229_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03229 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03229_batch.1

theorem psf13_t03231 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03229_batch.2

theorem psf13_t03233_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03233 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03233_batch.1

theorem psf13_t03236 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03233_batch.2

theorem psf13_t03230 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03228 psf13_t03229

theorem psf13_t03232 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03231 psf13_t03230

theorem psf13_t03234 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03233 psf13_t03232

theorem psf13_t03235 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03234 psf13_t03217

theorem psf13_t03237 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03235 psf13_t03236

#print axioms psf13_t03229_batch
#print axioms psf13_t03229
#print axioms psf13_t03231
#print axioms psf13_t03233_batch
#print axioms psf13_t03233
#print axioms psf13_t03236
#print axioms psf13_t03230
#print axioms psf13_t03232
#print axioms psf13_t03234
#print axioms psf13_t03235
#print axioms psf13_t03237

end FiveSeedForest
