import Penstemon53F

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf08_t00106_batch : pwlBlock (ppvVector true) (ppvMasks true) [] [false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by decide +kernel

theorem psf08_t00106 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00106_batch.1

theorem psf08_t00102 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00106_batch.2.1

theorem psf08_t00111 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00106_batch.2.2.1

theorem psf08_t00104 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00106_batch.2.2.2.1

theorem psf08_t00108 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00106_batch.2.2.2.2

theorem psf08_t00099 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00097 psf08_t00098

def psf08_k00100 : PnxKey :=
  (5,24548,18,403045444955434584626555580804354941070082048,403032594989593263164296639308433492748349833,[24547, 18481, 8053, 3001, 2887, 2503, 1801, 1291, 1213, 1153, 373])

theorem psf08_t00100 : pnxDone true psf08_k00100 = true :=
  by
    apply pwl_done (pnx_nil true)
    decide +kernel

theorem psf08_t00101 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by
    apply pwl_block (pnx_cons psf08_t00100 (pnx_nil true))
    decide +kernel

theorem psf08_t00103 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00101 psf08_t00102

theorem psf08_t00105 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00103 psf08_t00104

theorem psf08_t00107 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00106 psf08_t00105

theorem psf08_t00109 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00107 psf08_t00108

theorem psf08_t00110 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00109 psf08_t00099

theorem psf08_t00112 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00110 psf08_t00111

#print axioms psf08_t00106_batch
#print axioms psf08_t00106
#print axioms psf08_t00102
#print axioms psf08_t00111
#print axioms psf08_t00104
#print axioms psf08_t00108
#print axioms psf08_t00099
#print axioms psf08_t00100
#print axioms psf08_t00101
#print axioms psf08_t00103
#print axioms psf08_t00105
#print axioms psf08_t00107
#print axioms psf08_t00109
#print axioms psf08_t00110
#print axioms psf08_t00112

end FiveSeedForest
