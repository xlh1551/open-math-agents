import Pyrethrum53Search

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03037 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03026_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03026 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03026_batch.1

theorem psf13_t03033 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03026_batch.2.1

theorem psf13_t03044 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03026_batch.2.2.1

theorem psf13_t03035 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03026_batch.2.2.2.1

theorem psf13_t03031 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03026_batch.2.2.2.2.1

theorem psf13_t03029 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03026_batch.2.2.2.2.2.1

theorem psf13_t03040 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03026_batch.2.2.2.2.2.2.1

theorem psf13_t03046 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03026_batch.2.2.2.2.2.2.2.1

theorem psf13_t03048 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03026_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t03050 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03026_batch.2.2.2.2.2.2.2.2.2

theorem psf13_t03027_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03027 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03027_batch.1

theorem psf13_t03042 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03027_batch.2

theorem psf13_t03038 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03028 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03026 psf13_t03027

theorem psf13_t03030 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03028 psf13_t03029

theorem psf13_t03032 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03030 psf13_t03031

theorem psf13_t03034 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03032 psf13_t03033

theorem psf13_t03036 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03034 psf13_t03035

theorem psf13_t03039 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03037 psf13_t03038

theorem psf13_t03041 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03039 psf13_t03040

theorem psf13_t03043 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03041 psf13_t03042

theorem psf13_t03045 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03043 psf13_t03044

theorem psf13_t03047 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03045 psf13_t03046

theorem psf13_t03049 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03047 psf13_t03048

theorem psf13_t03051 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,true,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03049 psf13_t03050

def psf13_k03052 : PnxKey :=
  (4,4142798,15,369948041095981491689735955136297330303291320533922017041708921913344,369948005248023117444935350788320954328920264619716913568915814799787,[4142797, 22153, 8053, 6793, 5323, 4621, 4597, 3343, 3001, 2887, 1933, 1801, 1291, 1153, 631, 373, 241, 73])

theorem psf13_t03052 : pnxDone false psf13_k03052 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03053 : PnxKey :=
  (4,3245402,15,160916927535282864567354926078739163915315757898754467589182717952,160916922682915666570219813305054786571953138155596743614143460113,[3245401, 22153, 8053, 6793, 5323, 4621, 4597, 3343, 3001, 2887, 1933, 1291, 1153, 631, 373, 241, 73])

theorem psf13_t03053 : pnxDone false psf13_k03053 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03054 : PnxKey :=
  (4,3234338,15,178598143580099307737803914719131004788998411301947112497872896,178598138382814280322108560826919851911157755999552434643888413,[3234337, 8053, 6793, 5323, 4621, 4597, 3343, 3001, 2887, 1933, 1801, 1291, 1153, 631, 373, 241])

theorem psf13_t03054 : pnxDone false psf13_k03054 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03055 : PnxKey :=
  (4,3198422,15,3393364716240471389149311457685374864795965998171878292448083968,3393364629273471326120062655711477186311997363991496258233879847,[3198421, 22153, 8053, 6793, 5323, 4621, 4597, 3343, 3001, 2887, 1933, 1801, 1291, 631, 373, 241])

theorem psf13_t03055 : pnxDone false psf13_k03055 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k03056 : PnxKey :=
  (5,22154,16,178598198799497774904122000250698902361516299511620780376981504,178598138382814280322108560826919851911157755999552434643888413,[22153, 8053, 6793, 5323, 4621, 4597, 3343, 3001, 2887, 1933, 1801, 1291, 1153, 631, 373, 241, 73])

theorem psf13_t03056 : pnxDone false psf13_k03056 = true :=
  by
    apply pyt_done (pnx_cons psf13_t03052 (pnx_cons psf13_t03053 (pnx_cons psf13_t03054 (pnx_cons psf13_t03055 (pnx_nil false)))))
    decide +kernel

#print axioms psf13_t03037
#print axioms psf13_t03026_batch
#print axioms psf13_t03026
#print axioms psf13_t03033
#print axioms psf13_t03044
#print axioms psf13_t03035
#print axioms psf13_t03031
#print axioms psf13_t03029
#print axioms psf13_t03040
#print axioms psf13_t03046
#print axioms psf13_t03048
#print axioms psf13_t03050
#print axioms psf13_t03027_batch
#print axioms psf13_t03027
#print axioms psf13_t03042
#print axioms psf13_t03038
#print axioms psf13_t03028
#print axioms psf13_t03030
#print axioms psf13_t03032
#print axioms psf13_t03034
#print axioms psf13_t03036
#print axioms psf13_t03039
#print axioms psf13_t03041
#print axioms psf13_t03043
#print axioms psf13_t03045
#print axioms psf13_t03047
#print axioms psf13_t03049
#print axioms psf13_t03051
#print axioms psf13_t03052
#print axioms psf13_t03053
#print axioms psf13_t03054
#print axioms psf13_t03055
#print axioms psf13_t03056

end FiveSeedForest
