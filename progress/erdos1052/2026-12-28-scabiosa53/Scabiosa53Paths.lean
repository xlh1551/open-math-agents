import Scabiosa53M013

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02258_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02258 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02258_batch.1

theorem psf13_t02260 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02258_batch.2

theorem psf13_t02259 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02258 psf13_t02257

theorem psf13_t02261 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02259 psf13_t02260

#print axioms psf13_t02258_batch
#print axioms psf13_t02258
#print axioms psf13_t02260
#print axioms psf13_t02259
#print axioms psf13_t02261

end FiveSeedForest
