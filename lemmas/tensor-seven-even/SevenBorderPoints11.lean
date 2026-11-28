import SevenBorderData11
import TensorFixedBorderGeometry
namespace TensorFixedBorder.SevenData11

private def newXPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x8fc99577
  | 1 => 0x2d86c1af2
  | 2 => 0x517137679
  | 3 => 0x275a111ad
  | 4 => 0x15839c519
  | 5 => 0x5636f104d
  | 6 => 0x703028a00
  | _ => 0

def newX (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => newXPart0 i
  | _ => 0

private def newYPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x1def24fe58fb1a566
  | 1 => 0xb80c6d1ad0781280
  | 2 => 0x8ad08f546c7a8e3d
  | 3 => 0x19563d234a109bb70
  | 4 => 0xb287498c1c44a6b8
  | 5 => 0xb53683b01818082f
  | 6 => 0xc6830760c906d8e0
  | _ => 0

def newY (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => newYPart0 i
  | _ => 0

private def newZPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x3ab165362c41b974b0
  | 1 => 0x2ac48f942a95786806
  | 2 => 0x328c31b1abee39e2d6
  | 3 => 0x1b14f45def5411ccb3
  | 4 => 0x234b4c31d53672e302
  | 5 => 0x2c5ac9cf0ce537547
  | 6 => 0x3b66dc3160df23aee6
  | _ => 0

def newZ (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => newZPart0 i
  | _ => 0

private def oldXPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x2c40ebe79
  | 1 => 0x54b0a4d45
  | 2 => 0x22bae1eba
  | 3 => 0x40b7ba4da
  | 4 => 0x78e32f534
  | 5 => 0xfaf13639
  | 6 => 0x2e4f7c188
  | 7 => 0x5f58f30a6
  | 8 => 0x5269ef536
  | 9 => 0x2a0fbb089
  | 10 => 0x5111bf89d
  | 11 => 0x5b9650995
  | 12 => 0x1cb233e98
  | 13 => 0x58b37310a
  | 14 => 0x1782862da
  | 15 => 0x503bf5910
  | _ => 0

private def oldXPart1 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x6ea60c349
  | 1 => 0x32627524a
  | 2 => 0x57a26ad48
  | 3 => 0xe34113c2
  | 4 => 0x3f2d557b9
  | 5 => 0x72883df7e
  | 6 => 0x7b3e44d6f
  | 7 => 0x4905ab8b0
  | 8 => 0x3b59f0743
  | 9 => 0x3e4ba5b99
  | 10 => 0x5e6de3d04
  | 11 => 0x63c2d2729
  | 12 => 0x47295b012
  | 13 => 0x376caccfb
  | 14 => 0x3c8cb6574
  | 15 => 0x2b5438bcc
  | _ => 0

private def oldXPart2 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x4d8faa3d6
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => oldXPart0 i
  | 1 => oldXPart1 i
  | 2 => oldXPart2 i
  | _ => 0

private def oldYPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x7561b3a7360486
  | 1 => 0x606a8e497ee0b0
  | 2 => 0x676e7e8b52977d
  | 3 => 0xe03b258150f76
  | 4 => 0x342f1c5b701e34
  | 5 => 0x20d7f27be914ab
  | 6 => 0x6bcb1a31c380be
  | 7 => 0x4e722d79d55b8d
  | 8 => 0x54e51be9de17de
  | 9 => 0x6155a95fe81374
  | 10 => 0x37c99f43418b00
  | 11 => 0x3203cd69524656
  | 12 => 0x3e1dc1f02deeaf
  | 13 => 0x213eb94560f4d0
  | 14 => 0x69d91cfa4749f7
  | 15 => 0x40cd6fa4969f92
  | _ => 0

private def oldYPart1 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0xe351841abcc0e
  | 1 => 0x74f10c9072f248
  | 2 => 0x36878a99d62c78
  | 3 => 0x4df021ec3ddcd0
  | 4 => 0x51cb5226e704e3
  | 5 => 0x114d81321ad6a4
  | 6 => 0x7969c1f695108c
  | 7 => 0x70e89659516950
  | 8 => 0x4c72b51d0362fa
  | 9 => 0x306e7dfd452f74
  | 10 => 0x3ce8073c37ee60
  | 11 => 0x358a6f319d6c63
  | 12 => 0x747c3dd6f0e1f0
  | 13 => 0x7b7c49ef3174b
  | 14 => 0x1055150524f6f7
  | 15 => 0x784fae9e47c779
  | _ => 0

private def oldYPart2 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x4a136c59067851
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => oldYPart0 i
  | 1 => oldYPart1 i
  | 2 => oldYPart2 i
  | _ => 0

private def oldZPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0xe769c8c1468b831
  | 1 => 0xb550a01219c4784
  | 2 => 0xaeecc48c463842e
  | 3 => 0x8d095d66e40ea15
  | 4 => 0x6d177e354ec11eb
  | 5 => 0xa3f688b9301c53c
  | 6 => 0xafacbb276e1a2b
  | 7 => 0xca8158d2e281057
  | 8 => 0x9f8fdac013de54f
  | 9 => 0x347b50e3c5b20a3
  | 10 => 0x99b84f0bbc3cae1
  | 11 => 0x8d8ee820c83dda4
  | 12 => 0x4ecc376d4815e70
  | 13 => 0x7e433da0cc6906d
  | 14 => 0x75fb72bfae5b737
  | 15 => 0x4cc13e597a9684f
  | _ => 0

private def oldZPart1 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0xcfb074063aa4783
  | 1 => 0x7cfc449f2b18c0a
  | 2 => 0x6eb399889e4bbb4
  | 3 => 0x544195a27c10509
  | 4 => 0xd4eeef0f68e3c61
  | 5 => 0x5bda600742d2dd3
  | 6 => 0x3d1086592d24965
  | 7 => 0x17976203cabb756
  | 8 => 0x306c27759d76e43
  | 9 => 0xb0dde83987ddaf8
  | 10 => 0xcf2563c0e8c108b
  | 11 => 0x465b8844c71ce71
  | 12 => 0xcc346e25c7c9800
  | 13 => 0x4f00da18d61a25d
  | 14 => 0xd2cfa7d20e1cce9
  | 15 => 0x64a8bf58955414a
  | _ => 0

private def oldZPart2 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x4a428387b36de7a
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => oldZPart0 i
  | 1 => oldZPart1 i
  | 2 => oldZPart2 i
  | _ => 0

def points : Points := ⟨(fun t j => (newX t >>> (5*j))%32),
  (fun t j => (newY t >>> (5*j))%32),
  (fun t j => (newZ t >>> (5*j))%32),
  (fun t j => (oldX t >>> (5*j))%32),
  (fun t j => (oldY t >>> (5*j))%32),
  (fun t j => (oldZ t >>> (5*j))%32)⟩

def productCheck (i : ℕ) : Bool :=
  let s := atRow points 6 11 33 i
  (decide (sparseDot s (fun _ => 1 : _ → ℕ)*32 < 67108864)) &&
    (sparseDot s (fun j => word j.val) == 67108864^i + 31*quotient i)
end TensorFixedBorder.SevenData11
