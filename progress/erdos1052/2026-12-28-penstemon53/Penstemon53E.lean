import Penstemon53D

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf08_t00080_batch : pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by decide +kernel

theorem psf08_t00080 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00080_batch.1

theorem psf08_t00074 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00080_batch.2.1

theorem psf08_t00076 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00080_batch.2.2.1

theorem psf08_t00078 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00080_batch.2.2.2.1

theorem psf08_t00082 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00080_batch.2.2.2.2

def psf08_k00070 : PnxKey :=
  (4,57038,18,676134197894319724314475520734157851218902253568,676122739794600604246033873908071457628834640431,[57037, 46093, 14173, 9241, 8053, 3001, 2887, 2503, 1801, 1291, 1153])

theorem psf08_t00070 : pnxDone true psf08_k00070 = true :=
  by
    apply pwl_done (pnx_cons psf08_t00069 (pnx_nil true))
    decide +kernel

def psf08_k00071 : PnxKey :=
  (5,24548,18,7657737513652022957840533235441641572876156928,7657619304802272000121636146860236362218646827,[24547, 14173, 9241, 8053, 3001, 2887, 2503, 1801, 1291, 1213, 1153])

theorem psf08_t00071 : pnxDone true psf08_k00071 = true :=
  by
    apply pwl_done (pnx_nil true)
    decide +kernel

def psf08_k00072 : PnxKey :=
  (5,49058,19,23708648216589468101915810626810990083178496,23707799705270191950840978782849028985197049,[49057, 14173, 9241, 8053, 3001, 2887, 2503, 1801, 1213, 1153])

theorem psf08_t00072 : pnxDone true psf08_k00072 = true :=
  by
    apply pwl_done (pnx_nil true)
    decide +kernel

theorem psf08_t00073 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by
    apply pwl_block (pnx_cons psf08_t00071 (pnx_cons psf08_t00072 (pnx_cons psf08_t00070 (pnx_nil true))))
    decide +kernel

theorem psf08_t00075 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00073 psf08_t00074

theorem psf08_t00077 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00075 psf08_t00076

theorem psf08_t00079 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00077 psf08_t00078

theorem psf08_t00081 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00079 psf08_t00080

theorem psf08_t00083 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00081 psf08_t00082

#print axioms psf08_t00080_batch
#print axioms psf08_t00080
#print axioms psf08_t00074
#print axioms psf08_t00076
#print axioms psf08_t00078
#print axioms psf08_t00082
#print axioms psf08_t00070
#print axioms psf08_t00071
#print axioms psf08_t00072
#print axioms psf08_t00073
#print axioms psf08_t00075
#print axioms psf08_t00077
#print axioms psf08_t00079
#print axioms psf08_t00081
#print axioms psf08_t00083

end FiveSeedForest
