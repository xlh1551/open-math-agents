import Penstemon53E

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf08_t00096_batch : pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by decide +kernel

theorem psf08_t00096 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00096_batch.1

theorem psf08_t00088 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00096_batch.2.1

theorem psf08_t00090 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00096_batch.2.2.1

theorem psf08_t00092 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00096_batch.2.2.2.1

theorem psf08_t00098 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00096_batch.2.2.2.2.1

theorem psf08_t00086 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00096_batch.2.2.2.2.2

theorem psf08_t00084 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by
    apply pwl_block (pnx_cons psf08_t00061 (pnx_cons psf08_t00062 (pnx_cons psf08_t00063 (pnx_cons psf08_t00064 (pnx_cons psf08_t00065 (pnx_cons psf08_t00066 (pnx_cons psf08_t00067 (pnx_cons psf08_t00068 (pnx_nil true)))))))))
    decide +kernel

theorem psf08_t00085 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00083 psf08_t00084

theorem psf08_t00087 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00085 psf08_t00086

theorem psf08_t00089 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00087 psf08_t00088

theorem psf08_t00091 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00089 psf08_t00090

theorem psf08_t00093 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00091 psf08_t00092

theorem psf08_t00097 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00095 psf08_t00096

#print axioms psf08_t00096_batch
#print axioms psf08_t00096
#print axioms psf08_t00088
#print axioms psf08_t00090
#print axioms psf08_t00092
#print axioms psf08_t00098
#print axioms psf08_t00086
#print axioms psf08_t00084
#print axioms psf08_t00085
#print axioms psf08_t00087
#print axioms psf08_t00089
#print axioms psf08_t00091
#print axioms psf08_t00093
#print axioms psf08_t00097

end FiveSeedForest
