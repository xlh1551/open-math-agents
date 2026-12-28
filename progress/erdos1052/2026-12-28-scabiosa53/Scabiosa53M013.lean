import Scabiosa53M012

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02237_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02237 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02237_batch.1

theorem psf13_t02213 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02237_batch.2

theorem psf13_t02256_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02256 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02256_batch.1

theorem psf13_t02207 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02256_batch.2.1

theorem psf13_t02239 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02256_batch.2.2.1

theorem psf13_t02230 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02256_batch.2.2.2.1

theorem psf13_t02248 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02256_batch.2.2.2.2.1

theorem psf13_t02225 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02256_batch.2.2.2.2.2.1

theorem psf13_t02252 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02256_batch.2.2.2.2.2.2.1

theorem psf13_t02232 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02256_batch.2.2.2.2.2.2.2.1

theorem psf13_t02241 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02256_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t02209 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02256_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t02211 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02256_batch.2.2.2.2.2.2.2.2.2.2.1

theorem psf13_t02215 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02256_batch.2.2.2.2.2.2.2.2.2.2.2

theorem psf13_t02219_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02219 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02219_batch.1

theorem psf13_t02246 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02219_batch.2.1

theorem psf13_t02223 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02219_batch.2.2.1

theorem psf13_t02227 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02219_batch.2.2.2.1

theorem psf13_t02234 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02219_batch.2.2.2.2.1

theorem psf13_t02243 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02219_batch.2.2.2.2.2.1

theorem psf13_t02250 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02219_batch.2.2.2.2.2.2.1

theorem psf13_t02254 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02219_batch.2.2.2.2.2.2.2

theorem psf13_t02236_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02236 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02236_batch.1

theorem psf13_t02221 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02236_batch.2

theorem psf13_t02205 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02202 (pnx_nil false))
    decide +kernel

theorem psf13_t02206 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02204 psf13_t02205

theorem psf13_t02208 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02206 psf13_t02207

theorem psf13_t02210 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02208 psf13_t02209

theorem psf13_t02212 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02210 psf13_t02211

theorem psf13_t02214 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02212 psf13_t02213

theorem psf13_t02216 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02214 psf13_t02215

def psf13_k02217 : PnxKey :=
  (4,49058,16,2887389167247705268705873188007279207243179211762958336,2887388809641739705169124270693030362651209868123566763,[49057, 22153, 18481, 18313, 12553, 5323, 4597, 4027, 3001, 1933, 1213, 1153, 373])

theorem psf13_t02217 : pnxDone false psf13_k02217 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t02218 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02217 (pnx_nil false))
    decide +kernel

theorem psf13_t02220 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02218 psf13_t02219

theorem psf13_t02222 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02220 psf13_t02221

theorem psf13_t02224 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02222 psf13_t02223

theorem psf13_t02226 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02224 psf13_t02225

theorem psf13_t02228 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02226 psf13_t02227

theorem psf13_t02229 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02228 psf13_t02216

theorem psf13_t02231 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02229 psf13_t02230

theorem psf13_t02233 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02231 psf13_t02232

theorem psf13_t02235 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02233 psf13_t02234

theorem psf13_t02238 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02236 psf13_t02237

theorem psf13_t02240 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02238 psf13_t02239

theorem psf13_t02242 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02240 psf13_t02241

theorem psf13_t02244 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02242 psf13_t02243

theorem psf13_t02245 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02244 psf13_t02235

theorem psf13_t02247 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02245 psf13_t02246

theorem psf13_t02249 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02247 psf13_t02248

theorem psf13_t02251 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02249 psf13_t02250

theorem psf13_t02253 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02251 psf13_t02252

theorem psf13_t02255 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02253 psf13_t02254

theorem psf13_t02257 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02256 psf13_t02255

#print axioms psf13_t02237_batch
#print axioms psf13_t02237
#print axioms psf13_t02213
#print axioms psf13_t02256_batch
#print axioms psf13_t02256
#print axioms psf13_t02207
#print axioms psf13_t02239
#print axioms psf13_t02230
#print axioms psf13_t02248
#print axioms psf13_t02225
#print axioms psf13_t02252
#print axioms psf13_t02232
#print axioms psf13_t02241
#print axioms psf13_t02209
#print axioms psf13_t02211
#print axioms psf13_t02215
#print axioms psf13_t02219_batch
#print axioms psf13_t02219
#print axioms psf13_t02246
#print axioms psf13_t02223
#print axioms psf13_t02227
#print axioms psf13_t02234
#print axioms psf13_t02243
#print axioms psf13_t02250
#print axioms psf13_t02254
#print axioms psf13_t02236_batch
#print axioms psf13_t02236
#print axioms psf13_t02221
#print axioms psf13_t02205
#print axioms psf13_t02206
#print axioms psf13_t02208
#print axioms psf13_t02210
#print axioms psf13_t02212
#print axioms psf13_t02214
#print axioms psf13_t02216
#print axioms psf13_t02217
#print axioms psf13_t02218
#print axioms psf13_t02220
#print axioms psf13_t02222
#print axioms psf13_t02224
#print axioms psf13_t02226
#print axioms psf13_t02228
#print axioms psf13_t02229
#print axioms psf13_t02231
#print axioms psf13_t02233
#print axioms psf13_t02235
#print axioms psf13_t02238
#print axioms psf13_t02240
#print axioms psf13_t02242
#print axioms psf13_t02244
#print axioms psf13_t02245
#print axioms psf13_t02247
#print axioms psf13_t02249
#print axioms psf13_t02251
#print axioms psf13_t02253
#print axioms psf13_t02255
#print axioms psf13_t02257

end FiveSeedForest
