import Santolina53M008

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t01274 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t01270_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01270 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01270_batch.1

theorem psf13_t01281 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01270_batch.2.1

theorem psf13_t01272 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01270_batch.2.2.1

theorem psf13_t01279 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01270_batch.2.2.2

theorem psf13_t01276 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t01271 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01270 psf13_t01269

theorem psf13_t01273 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01271 psf13_t01272

theorem psf13_t01275 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01274 psf13_t01273

theorem psf13_t01277 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01275 psf13_t01276

theorem psf13_t01278 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01277 psf13_t01224

theorem psf13_t01280 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01278 psf13_t01279

theorem psf13_t01282 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01280 psf13_t01281

theorem psf13_t01283 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01282 psf13_t01148

theorem psf13_t01285 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01283 psf13_t01284

theorem psf13_t01287 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01285 psf13_t01286

theorem psf13_t01519 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01518 psf13_t01287

theorem psf13_t01520 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01519 psf13_t00985

#print axioms psf13_t01274
#print axioms psf13_t01270_batch
#print axioms psf13_t01270
#print axioms psf13_t01281
#print axioms psf13_t01272
#print axioms psf13_t01279
#print axioms psf13_t01276
#print axioms psf13_t01271
#print axioms psf13_t01273
#print axioms psf13_t01275
#print axioms psf13_t01277
#print axioms psf13_t01278
#print axioms psf13_t01280
#print axioms psf13_t01282
#print axioms psf13_t01283
#print axioms psf13_t01285
#print axioms psf13_t01287
#print axioms psf13_t01519
#print axioms psf13_t01520

end FiveSeedForest
