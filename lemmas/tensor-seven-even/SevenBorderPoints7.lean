import SevenBorderData7
import TensorFixedBorderGeometry
namespace TensorFixedBorder.SevenData7

private def newXPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x217d2fb6c
  | 1 => 0x6c1a08a4a
  | 2 => 0x7756f72c2
  | 3 => 0x495cbf2a1
  | 4 => 0x2874f54a5
  | 5 => 0x3225bd58c
  | 6 => 0x1f0d0c0a4
  | _ => 0

def newX (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => newXPart0 i
  | _ => 0

private def newYPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x1cf09db2cf12
  | 1 => 0x4e48c556e07
  | 2 => 0x4624920cbb3
  | 3 => 0x146ef9821569
  | 4 => 0x1b52a8fe888f
  | 5 => 0x24f192c0632
  | 6 => 0x1c322139807
  | _ => 0

def newY (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => newYPart0 i
  | _ => 0

private def newZPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0xa665d0125fa6
  | 1 => 0x318a2ef223663
  | 2 => 0x38253d3411026
  | 3 => 0x272a609b598a5
  | 4 => 0x2285c0639928b
  | 5 => 0x16d1d32bf044e
  | 6 => 0x273def4cd7295
  | _ => 0

def newZ (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => newZPart0 i
  | _ => 0

private def oldXPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x1b80cddd7
  | 1 => 0x60f3bd950
  | 2 => 0x6c17e9176
  | 3 => 0x9cc14dcb
  | 4 => 0x5541c4f5e
  | 5 => 0xcf73f823
  | 6 => 0x6efa7b835
  | 7 => 0x1f9c89dd9
  | 8 => 0x1284d8644
  | 9 => 0x10eed5ee2
  | 10 => 0x2293a61a4
  | 11 => 0x3b0ddae25
  | 12 => 0x1adebe661
  | 13 => 0xec3e2cea
  | 14 => 0x6594e88
  | 15 => 0x34c97f392
  | _ => 0

private def oldXPart1 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x3b933a771
  | 1 => 0x6078a8e5a
  | 2 => 0x117100fcf
  | 3 => 0x543a49e19
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => oldXPart0 i
  | 1 => oldXPart1 i
  | _ => 0

private def oldYPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x40b5cc727
  | 1 => 0x67dea564c
  | 2 => 0x24ae1d8e2
  | 3 => 0x227514ebc
  | 4 => 0x3064f66a4
  | 5 => 0x5fa6d2667
  | 6 => 0x1f2bab624
  | 7 => 0x65a73d7de
  | 8 => 0x20edc10c
  | 9 => 0x533d5ae8f
  | 10 => 0x55cee9de5
  | 11 => 0x4823db54b
  | 12 => 0x7a8f74b5a
  | 13 => 0x12907947d
  | 14 => 0x79298151c
  | 15 => 0x468f1768a
  | _ => 0

private def oldYPart1 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x484f0b05b
  | 1 => 0x4d715d996
  | 2 => 0x711480cee
  | 3 => 0xc27eae25
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => oldYPart0 i
  | 1 => oldYPart1 i
  | _ => 0

private def oldZPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x75e5714142
  | 1 => 0xdec0cd0a28
  | 2 => 0x86602bb8de
  | 3 => 0xa34cb57439
  | 4 => 0xf08f5bade1
  | 5 => 0xc1280b9c6
  | 6 => 0x2a57edcdc1
  | 7 => 0x94e6e651f1
  | 8 => 0x4b506c400f
  | 9 => 0x56c73b71e9
  | 10 => 0xc5f9d1dfaf
  | 11 => 0x82ee8ca1ad
  | 12 => 0x87b0955aeb
  | 13 => 0xbf6999e742
  | 14 => 0x590227a380
  | 15 => 0x3a9da1cf5c
  | _ => 0

private def oldZPart1 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x27a606bbaa
  | 1 => 0x7cfb808dd2
  | 2 => 0xe81fe9ca1d
  | 3 => 0xe8d7d9bf67
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => oldZPart0 i
  | 1 => oldZPart1 i
  | _ => 0

def points : Points := ⟨(fun t j => (newX t >>> (5*j))%32),
  (fun t j => (newY t >>> (5*j))%32),
  (fun t j => (newZ t >>> (5*j))%32),
  (fun t j => (oldX t >>> (5*j))%32),
  (fun t j => (oldY t >>> (5*j))%32),
  (fun t j => (oldZ t >>> (5*j))%32)⟩

def productCheck (i : ℕ) : Bool :=
  let s := atRow points 6 7 20 i
  (decide (sparseDot s (fun _ => 1 : _ → ℕ)*32 < 67108864)) &&
    (sparseDot s (fun j => word j.val) == 67108864^i + 31*quotient i)
end TensorFixedBorder.SevenData7
