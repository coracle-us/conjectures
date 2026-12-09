import OOOOOOB.Cert.Chunk00
import OOOOOOB.Cert.Chunk01
import OOOOOOB.Cert.Chunk02
import OOOOOOB.Cert.Chunk03
import OOOOOOB.Cert.Chunk04
import OOOOOOB.Cert.Chunk05
import OOOOOOB.Cert.Chunk06
import OOOOOOB.Cert.Chunk07
import OOOOOOB.Cert.Chunk08
import OOOOOOB.Cert.Chunk09
import OOOOOOB.Cert.Chunk10
import OOOOOOB.Cert.Chunk11
import OOOOOOB.Cert.Chunk12
import OOOOOOB.Cert.Chunk13
import OOOOOOB.Cert.Chunk14
import OOOOOOB.Cert.Chunk15
import OOOOOOB.Cert.Chunk16
import OOOOOOB.Cert.Chunk17
import OOOOOOB.Cert.Chunk18
import OOOOOOB.Cert.Chunk19
import OOOOOOB.Cert.Chunk20
import OOOOOOB.Cert.Chunk21
import OOOOOOB.Cert.Chunk22
import OOOOOOB.Cert.Chunk23
import OOOOOOB.Cert.Chunk24
import OOOOOOB.Cert.Chunk25
import OOOOOOB.Cert.Chunk26
import OOOOOOB.Cert.Chunk27
import OOOOOOB.Cert.Chunk28
import OOOOOOB.Cert.Chunk29
import OOOOOOB.Cert.Chunk30
import OOOOOOB.Cert.Chunk31

namespace OOOOOOB

theorem kt_all_nd (P : Nat → Nat → Bool) (k r : Nat) (l r' : KT)
    (hp : P k r = true) (hl : l.all P = true) (hr : r'.all P = true) :
    (KT.nd k r l r').all P = true := by
  simp only [KT.all, hp, hl, hr, Bool.and_self]

section
set_option maxHeartbeats 2000000

private theorem sp00 : checkNode certTree 1076887560 0x1841872d3 = true := by decide
private theorem sp01 : checkNode certTree 39878694 0x4100310114200304e2cb1ce = true := by decide
private theorem sp02 : checkNode certTree 4227204 0x10c010100000144e1c8 = true := by decide
private theorem sp03 : checkNode certTree 1147010 0x10400010c01041ce28a = true := by decide
private theorem sp04 : checkNode certTree 131176 0x30010400c7208 = true := by decide
private theorem sp05 : checkNode certTree 2232354 0x10840c30000010800400c71c9289 = true := by decide
private theorem sp06 : checkNode certTree 34606339 0x10820021000810001111cf248 = true := by decide
private theorem sp07 : checkNode certTree 7438433 0x410c40040432081dd = true := by decide
private theorem sp08 : checkNode certTree 35783777 0xc00014400810050c304304f000408390388 = true := by decide
private theorem sp09 : checkNode certTree 134217800 0x45145008487 = true := by decide
private theorem sp10 : checkNode certTree 71304257 0x400538010204004045130c1cb = true := by decide
private theorem sp11 : checkNode certTree 68192448 0xc414108100100304400820c308 = true := by decide
private theorem sp12 : checkNode certTree 101720128 0x21050010850402c8249 = true := by decide
private theorem sp13 : checkNode certTree 203426816 0x210510304c314 = true := by decide
private theorem sp14 : checkNode certTree 137400322 0x30401430051000c410b1cb44c = true := by decide
private theorem sp15 : checkNode certTree 1074793541 0x4008418108008000200f1c81c7 = true := by decide
private theorem sp16 : checkNode certTree 2152760448 0x450450441001041421162162d1 = true := by decide
private theorem sp17 : checkNode certTree 1144094755 0x100110100500514404010504010444a1cc30b = true := by decide
private theorem sp18 : checkNode certTree 1108476966 0x51830400400020830051800811040060473ce2511ce = true := by decide
private theorem sp19 : checkNode certTree 1081081988 0x1001001061042c7451 = true := by decide
private theorem sp20 : checkNode certTree 1140883778 0x4110318000504300318748840c = true := by decide
private theorem sp21 : checkNode certTree 2147517536 0x46501188086218358 = true := by decide
private theorem sp22 : checkNode certTree 1178599458 0x4004510510518000405130b1cc = true := by decide
private theorem sp23 : checkNode certTree 2148697124 0x450c50021060010000440c10841c7248351 = true := by decide
private theorem sp24 : checkNode certTree 3222339622 0x10830001010001440512871ce = true := by decide
private theorem sp25 : checkNode certTree 2215706688 0x318314404c2c31042c935e74d59d = true := by decide
private theorem sp26 : checkNode certTree 2183139457 0x41401820000420811021060830453083cd258 = true := by decide
private theorem sp27 : checkNode certTree 2281736229 0x1816c50000c50401800860c20031d31c84c9 = true := by decide
private theorem sp28 : checkNode certTree 3288401955 0x4904101b0801450000c01410400021c7307309 = true := by decide
private theorem sp29 : checkNode certTree 3254813767 0x451811410000c60400030014083471c8 = true := by decide
private theorem sp30 : checkNode certTree 4296048741 0x1800420061861041872134d3 = true := by decide

theorem certTree_ok : certTree.all (checkNode certTree) = true := by
  change ((KT.nd 1076887560 0x1841872d3 (KT.nd 39878694 0x4100310114200304e2cb1ce (KT.nd 4227204 0x10c010100000144e1c8 (KT.nd 1147010 0x10400010c01041ce28a (KT.nd 131176 0x30010400c7208 sub00 sub01) (KT.nd 2232354 0x10840c30000010800400c71c9289 sub02 sub03)) (KT.nd 34606339 0x10820021000810001111cf248 (KT.nd 7438433 0x410c40040432081dd sub04 sub05) (KT.nd 35783777 0xc00014400810050c304304f000408390388 sub06 sub07))) (KT.nd 134217800 0x45145008487 (KT.nd 71304257 0x400538010204004045130c1cb (KT.nd 68192448 0xc414108100100304400820c308 sub08 sub09) (KT.nd 101720128 0x21050010850402c8249 sub10 sub11)) (KT.nd 203426816 0x210510304c314 (KT.nd 137400322 0x30401430051000c410b1cb44c sub12 sub13) (KT.nd 1074793541 0x4008418108008000200f1c81c7 sub14 sub15)))) (KT.nd 2152760448 0x450450441001041421162162d1 (KT.nd 1144094755 0x100110100500514404010504010444a1cc30b (KT.nd 1108476966 0x51830400400020830051800811040060473ce2511ce (KT.nd 1081081988 0x1001001061042c7451 sub16 sub17) (KT.nd 1140883778 0x4110318000504300318748840c sub18 sub19)) (KT.nd 2147517536 0x46501188086218358 (KT.nd 1178599458 0x4004510510518000405130b1cc sub20 sub21) (KT.nd 2148697124 0x450c50021060010000440c10841c7248351 sub22 sub23))) (KT.nd 3222339622 0x10830001010001440512871ce (KT.nd 2215706688 0x318314404c2c31042c935e74d59d (KT.nd 2183139457 0x41401820000420811021060830453083cd258 sub24 sub25) (KT.nd 2281736229 0x1816c50000c50401800860c20031d31c84c9 sub26 sub27)) (KT.nd 3288401955 0x4904101b0801450000c01410400021c7307309 (KT.nd 3254813767 0x451811410000c60400030014083471c8 sub28 sub29) (KT.nd 4296048741 0x1800420061861041872134d3 sub30 sub31)))))).all (checkNode certTree) = true
  apply kt_all_nd
  · exact sp00
  ·
    apply kt_all_nd
    · exact sp01
    ·
      apply kt_all_nd
      · exact sp02
      ·
        apply kt_all_nd
        · exact sp03
        ·
          apply kt_all_nd
          · exact sp04
          ·
            exact sub00_ok
          ·
            exact sub01_ok
        ·
          apply kt_all_nd
          · exact sp05
          ·
            exact sub02_ok
          ·
            exact sub03_ok
      ·
        apply kt_all_nd
        · exact sp06
        ·
          apply kt_all_nd
          · exact sp07
          ·
            exact sub04_ok
          ·
            exact sub05_ok
        ·
          apply kt_all_nd
          · exact sp08
          ·
            exact sub06_ok
          ·
            exact sub07_ok
    ·
      apply kt_all_nd
      · exact sp09
      ·
        apply kt_all_nd
        · exact sp10
        ·
          apply kt_all_nd
          · exact sp11
          ·
            exact sub08_ok
          ·
            exact sub09_ok
        ·
          apply kt_all_nd
          · exact sp12
          ·
            exact sub10_ok
          ·
            exact sub11_ok
      ·
        apply kt_all_nd
        · exact sp13
        ·
          apply kt_all_nd
          · exact sp14
          ·
            exact sub12_ok
          ·
            exact sub13_ok
        ·
          apply kt_all_nd
          · exact sp15
          ·
            exact sub14_ok
          ·
            exact sub15_ok
  ·
    apply kt_all_nd
    · exact sp16
    ·
      apply kt_all_nd
      · exact sp17
      ·
        apply kt_all_nd
        · exact sp18
        ·
          apply kt_all_nd
          · exact sp19
          ·
            exact sub16_ok
          ·
            exact sub17_ok
        ·
          apply kt_all_nd
          · exact sp20
          ·
            exact sub18_ok
          ·
            exact sub19_ok
      ·
        apply kt_all_nd
        · exact sp21
        ·
          apply kt_all_nd
          · exact sp22
          ·
            exact sub20_ok
          ·
            exact sub21_ok
        ·
          apply kt_all_nd
          · exact sp23
          ·
            exact sub22_ok
          ·
            exact sub23_ok
    ·
      apply kt_all_nd
      · exact sp24
      ·
        apply kt_all_nd
        · exact sp25
        ·
          apply kt_all_nd
          · exact sp26
          ·
            exact sub24_ok
          ·
            exact sub25_ok
        ·
          apply kt_all_nd
          · exact sp27
          ·
            exact sub26_ok
          ·
            exact sub27_ok
      ·
        apply kt_all_nd
        · exact sp28
        ·
          apply kt_all_nd
          · exact sp29
          ·
            exact sub28_ok
          ·
            exact sub29_ok
        ·
          apply kt_all_nd
          · exact sp30
          ·
            exact sub30_ok
          ·
            exact sub31_ok

end

end OOOOOOB
