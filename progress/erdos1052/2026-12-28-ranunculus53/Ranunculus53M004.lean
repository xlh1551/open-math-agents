import Ranunculus53M003

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03200 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03219_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03219 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03219_batch.1

theorem psf13_t03215 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03219_batch.2.1

theorem psf13_t03223 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03219_batch.2.2.1

theorem psf13_t03207 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03219_batch.2.2.2.1

theorem psf13_t03205 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03219_batch.2.2.2.2.1

theorem psf13_t03221 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03219_batch.2.2.2.2.2

theorem psf13_t03209_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03209 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03209_batch.1

theorem psf13_t03225 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03209_batch.2

theorem psf13_t03203_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03203 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03203_batch.1

theorem psf13_t03227 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03203_batch.2

theorem psf13_t03213_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03213 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03213_batch.1

theorem psf13_t03218 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03213_batch.2

theorem psf13_t03202_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03202 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03202_batch.1

theorem psf13_t03211 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03202_batch.2

theorem psf13_t03201 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03200 psf13_t03199

theorem psf13_t03204 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03202 psf13_t03203

theorem psf13_t03206 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03204 psf13_t03205

theorem psf13_t03208 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03206 psf13_t03207

theorem psf13_t03210 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03209 psf13_t03208

theorem psf13_t03212 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03210 psf13_t03211

theorem psf13_t03214 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03212 psf13_t03213

theorem psf13_t03216 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03215 psf13_t03214

theorem psf13_t03217 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03216 psf13_t03201

theorem psf13_t03220 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03218 psf13_t03219

theorem psf13_t03222 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03220 psf13_t03221

theorem psf13_t03224 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03222 psf13_t03223

theorem psf13_t03226 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03225 psf13_t03224

theorem psf13_t03228 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03226 psf13_t03227

#print axioms psf13_t03200
#print axioms psf13_t03219_batch
#print axioms psf13_t03219
#print axioms psf13_t03215
#print axioms psf13_t03223
#print axioms psf13_t03207
#print axioms psf13_t03205
#print axioms psf13_t03221
#print axioms psf13_t03209_batch
#print axioms psf13_t03209
#print axioms psf13_t03225
#print axioms psf13_t03203_batch
#print axioms psf13_t03203
#print axioms psf13_t03227
#print axioms psf13_t03213_batch
#print axioms psf13_t03213
#print axioms psf13_t03218
#print axioms psf13_t03202_batch
#print axioms psf13_t03202
#print axioms psf13_t03211
#print axioms psf13_t03201
#print axioms psf13_t03204
#print axioms psf13_t03206
#print axioms psf13_t03208
#print axioms psf13_t03210
#print axioms psf13_t03212
#print axioms psf13_t03214
#print axioms psf13_t03216
#print axioms psf13_t03217
#print axioms psf13_t03220
#print axioms psf13_t03222
#print axioms psf13_t03224
#print axioms psf13_t03226
#print axioms psf13_t03228

end FiveSeedForest
