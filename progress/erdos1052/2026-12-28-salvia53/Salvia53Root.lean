import Salvia53M011

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t00930 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00929 psf13_t00874

theorem psf13_t00974 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00973 psf13_t00930

theorem psf13_t00976 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00974 psf13_t00975

#print axioms psf13_t00930
#print axioms psf13_t00974
#print axioms psf13_t00976

end FiveSeedForest
