import Saxifrage53M004

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

def psf13_k02342 : PnxKey :=
  (5,46094,17,20592791249526941908802096446557480431843621862375424,20592553576031185041830894410467581353204439792521601,[46093, 18481, 18313, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1153, 373, 73])

theorem psf13_t02342 : pnxDone false psf13_k02342 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02343 : PnxKey :=
  (2,8432618,15,18273359395383462403236567218449184606147088086683996027205189632,18273359260312222595737449702146831693134659601815169690061588267,[8432617, 49057, 46093, 22153, 18313, 9241, 8053, 6793, 5323, 4597, 3001, 1933, 1153, 373, 73])

theorem psf13_t02343 : pnxDone false psf13_k02343 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02344 : PnxKey :=
  (2,8462498,15,18338108924353420111099821132208965423422635522554748582585434112,18338108781125110030121485003769666657435291224035248587307857487,[8462497, 49057, 46093, 22153, 18313, 9241, 8053, 6793, 5323, 4597, 3001, 1933, 1153, 373, 73])

theorem psf13_t02344 : pnxDone false psf13_k02344 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02345 : PnxKey :=
  (3,49058,16,4333971149260890753899191014710898077345879241683571310592,4333970603272251297458855530310238574339466012053473711263,[49057, 46093, 22153, 18313, 9241, 8053, 6793, 5323, 4597, 3001, 1933, 1153, 373, 73])

theorem psf13_t02345 : pnxDone false psf13_k02345 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02343 (pnx_cons psf13_t02344 (pnx_nil false)))
    decide +kernel

def psf13_k02346 : PnxKey :=
  (4,42194,17,3469641779220360192430481242974428404317269698698859773952,3469577574364766274142961906536451379457356447322586987687,[42193, 22153, 18313, 9241, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t02346 : pnxDone false psf13_k02346 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02347 : PnxKey :=
  (4,46094,17,228108394467489245705357261960240920474286242575513812992,228103715961697436708360817384749398649445579581761774277,[46093, 22153, 18313, 9241, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1153, 373, 73])

theorem psf13_t02347 : pnxDone false psf13_k02347 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02345 (pnx_nil false))
    decide +kernel

def psf13_k02348 : PnxKey :=
  (5,22154,18,12005965438963159483678578472122545138537704737990508544,12005458734826180879387411441302599928918188399040093383,[22153, 18313, 9241, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 373, 73])

theorem psf13_t02348 : pnxDone false psf13_k02348 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02346 (pnx_cons psf13_t02347 (pnx_nil false)))
    decide +kernel

theorem psf13_t02349 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02348 (pnx_nil false))
    decide +kernel

theorem psf13_t02350 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02341 (pnx_cons psf13_t02342 (pnx_nil false)))
    decide +kernel

theorem psf13_t02351 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02349 psf13_t02350

def psf13_k02352 : PnxKey :=
  (4,46094,17,228108507692426366022815997352178401720566099579982839808,228103715961697436708360817384749398649445579581761774277,[46093, 22153, 18481, 9157, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1153, 373, 73])

theorem psf13_t02352 : pnxDone false psf13_k02352 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

#print axioms psf13_t02342
#print axioms psf13_t02343
#print axioms psf13_t02344
#print axioms psf13_t02345
#print axioms psf13_t02346
#print axioms psf13_t02347
#print axioms psf13_t02348
#print axioms psf13_t02349
#print axioms psf13_t02350
#print axioms psf13_t02351
#print axioms psf13_t02352

end FiveSeedForest
