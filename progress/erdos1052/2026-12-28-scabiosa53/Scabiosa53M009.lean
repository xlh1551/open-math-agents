import Scabiosa53M008

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02059_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02059 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02059_batch.1

theorem psf13_t02061 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02059_batch.2

def psf13_k02054 : PnxKey :=
  (5,73454,17,260667196151498333798196845219049034772442819592192,260665235139635253694061954562880776622841010031919,[73453, 18481, 18313, 8053, 6277, 5323, 4597, 3001, 1291, 1213, 1153, 373])

theorem psf13_t02054 : pnxDone false psf13_k02054 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02055 : PnxKey :=
  (5,49058,17,260665431391593118406609732200809328589582079361024,260665235139635253694061954562880776622841010031919,[49057, 18481, 18313, 8053, 6277, 5323, 4597, 3001, 1933, 1213, 1153, 373])

theorem psf13_t02055 : pnxDone false psf13_k02055 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02050 (pnx_cons psf13_t02051 (pnx_cons psf13_t02052 (pnx_nil false))))
    decide +kernel

def psf13_k02056 : PnxKey :=
  (4,46094,17,2887413094608732993255602631484933640022454106960429056,2887388809641739705169124270693030362651209868123566763,[46093, 22153, 18313, 9241, 8053, 6277, 5323, 4597, 3001, 1933, 1291, 1153, 373])

theorem psf13_t02056 : pnxDone false psf13_k02056 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02057 : PnxKey :=
  (4,57038,17,4334025096249789391711451331985409327045111994709077655552,4333970603272251297458855530310238574339466012053473711263,[57037, 22153, 18313, 9241, 8053, 6277, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t02057 : pnxDone false psf13_k02057 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t02058 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02056 (pnx_cons psf13_t02057 (pnx_nil false)))
    decide +kernel

theorem psf13_t02060 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02058 psf13_t02059

theorem psf13_t02062 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02060 psf13_t02061

theorem psf13_t02063 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02053 (pnx_cons psf13_t02054 (pnx_cons psf13_t02055 (pnx_nil false))))
    decide +kernel

theorem psf13_t02064 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02062 psf13_t02063

def psf13_k02065 : PnxKey :=
  (4,46094,17,2887414527818443844338583867316322458453390591571001344,2887388809641739705169124270693030362651209868123566763,[46093, 22153, 18481, 9157, 8053, 6277, 5323, 4597, 3001, 1933, 1291, 1153, 373])

theorem psf13_t02065 : pnxDone false psf13_k02065 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02066 : PnxKey :=
  (5,22154,18,151972482686905707295368157032725105421819486150852608,151967832086407352903638119510159492771116308848608777,[22153, 18481, 9157, 8053, 6277, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t02066 : pnxDone false psf13_k02066 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02065 (pnx_nil false))
    decide +kernel

#print axioms psf13_t02059_batch
#print axioms psf13_t02059
#print axioms psf13_t02061
#print axioms psf13_t02054
#print axioms psf13_t02055
#print axioms psf13_t02056
#print axioms psf13_t02057
#print axioms psf13_t02058
#print axioms psf13_t02060
#print axioms psf13_t02062
#print axioms psf13_t02063
#print axioms psf13_t02064
#print axioms psf13_t02065
#print axioms psf13_t02066

end FiveSeedForest
