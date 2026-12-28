import Scabiosa53M007

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02047 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t02042_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02042 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02042_batch.1

theorem psf13_t02045 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02042_batch.2

theorem psf13_t02048_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02048 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02048_batch.1

theorem psf13_t02043 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02048_batch.2

theorem psf13_t02044 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02042 psf13_t02043

theorem psf13_t02046 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02044 psf13_t02045

theorem psf13_t02049 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02047 psf13_t02048

def psf13_k02050 : PnxKey :=
  (4,1510322,16,196844237502391155092494608673629272982373097841310564352,196844219633282097814861519669659610155281239976713983959,[1510321, 49057, 18481, 18313, 8053, 6277, 5323, 4597, 3001, 1933, 1213, 1153, 373])

theorem psf13_t02050 : pnxDone false psf13_k02050 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02051 : PnxKey :=
  (4,1659878,16,216336277130991705300704071228141392955644866571769217024,216336244586553742815596084507962708869584045024880822941,[1659877, 49057, 18481, 18313, 8053, 6277, 5323, 4597, 3001, 1933, 1213, 1153, 373])

theorem psf13_t02051 : pnxDone false psf13_k02051 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02052 : PnxKey :=
  (4,1442018,16,260665250627253566755299965880463673535811190521856,260665235139635253694061954562880776622841010031919,[1442017, 49057, 18481, 18313, 8053, 6277, 5323, 4597, 3001, 1213, 1153])

theorem psf13_t02052 : pnxDone false psf13_k02052 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02053 : PnxKey :=
  (5,57038,17,391259928358326946871478461596489636996153760750239744,391258517944592515794786993798884045710884356057910419,[57037, 18481, 18313, 8053, 6277, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t02053 : pnxDone false psf13_k02053 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

#print axioms psf13_t02047
#print axioms psf13_t02042_batch
#print axioms psf13_t02042
#print axioms psf13_t02045
#print axioms psf13_t02048_batch
#print axioms psf13_t02048
#print axioms psf13_t02043
#print axioms psf13_t02044
#print axioms psf13_t02046
#print axioms psf13_t02049
#print axioms psf13_t02050
#print axioms psf13_t02051
#print axioms psf13_t02052
#print axioms psf13_t02053

end FiveSeedForest
