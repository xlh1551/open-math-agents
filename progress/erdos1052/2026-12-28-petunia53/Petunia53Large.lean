import Perilla53Complete

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02440 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply prl_block (pnx_nil false)
    decide +kernel

def psf13_k01916 : PnxKey :=
  (3,1659878,16,14955664895098402438890284444089358196098623681412597662940659712,14955661423801281505019721205139040962092054974928115029352649137,[1659877, 237157, 22153, 12553, 9241, 9157, 8053, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t01916 : pnxDone false psf13_k01916 = true :=
  by
    apply prl_done (pnx_nil false)
    decide +kernel

#print axioms psf13_t02440
#print axioms psf13_t01916

end FiveSeedForest
