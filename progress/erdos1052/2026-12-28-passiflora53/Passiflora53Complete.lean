import Papaver53Complete

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

def psf08_k00030 : PnxKey :=
  (4,2084414,16,23873754643918698102677053557437255697688428544,23873754303207083294496865634328972188093428343,[2084413, 636211, 18481, 14173, 8053, 2503, 1801, 1291, 1213, 1153])

theorem psf08_t00030 : pnxDone true psf08_k00030 = true :=
  by
    apply pnx_done (pnx_nil true)
    decide +kernel

def psf08_k00066 : PnxKey :=
  (5,636212,17,66132316059239010140916079126661901647347712,66132283388385272283924835552157817695549663,[636211, 18481, 14173, 8053, 2887, 2503, 1801, 1291, 1213, 1153])

theorem psf08_t00066 : pnxDone true psf08_k00066 = true :=
  by
    apply pnx_done (pnx_cons psf08_t00030 (pnx_nil true))
    decide +kernel

def psf08_k00094 : PnxKey :=
  (5,33494,18,274981291494193152714180057612349788318072832,274971073035917711075266421506340399892022283,[33493, 9241, 8053, 3001, 2887, 2503, 1801, 1291, 1213, 1153, 373])

theorem psf08_t00094 : pnxDone true psf08_k00094 = true :=
  by
    apply pnx_done (pnx_nil true)
    decide +kernel

theorem psf08_t00095 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by
    apply pnx_block (pnx_cons psf08_t00094 (pnx_nil true))
    decide +kernel

#print axioms psf08_t00030
#print axioms psf08_t00066
#print axioms psf08_t00094
#print axioms psf08_t00095

end FiveSeedForest
