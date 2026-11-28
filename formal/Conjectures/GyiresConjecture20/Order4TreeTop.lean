import Conjectures.GyiresConjecture20.Order4Outer
import Conjectures.GyiresConjecture20.Order4Tree1
import Conjectures.GyiresConjecture20.Order4Tree2
import Conjectures.GyiresConjecture20.Order4Tree3
import Conjectures.GyiresConjecture20.Order4Tree4

namespace GyiresConjecture20
namespace Order4

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def rootCertTree : CertTree :=
  (CertTree.split 2 699050 (CertTree.split 0 262144 shardTree2 (CertTree.split 0 393216 (CertTree.split 2 262144 (CertTree.split 3 458752 (CertTree.split 3 229376 (CertTree.split 1 294912 (CertTree.split 3 152917 (CertTree.split 2 196608 (CertTree.split 1 221184 shardTree22 shardTree23) shardTree15) shardTree13) (CertTree.split 3 114688 (CertTree.split 2 196608 (CertTree.split 1 349525 shardTree20 shardTree21) shardTree18) shardTree16)) shardTree11) shardTree10) shardTree8) (CertTree.split 0 830122 (CertTree.split 0 538851 (CertTree.split 2 349525 (CertTree.split 3 345951 (CertTree.split 1 404138 (CertTree.split 2 233016 (CertTree.split 3 230634 (CertTree.split 1 303103 (CertTree.split 3 153756 (CertTree.split 0 490306 (CertTree.split 2 174762 shardTree26 shardTree27) shardTree17) shardTree14) (CertTree.split 2 155344 (CertTree.split 0 490306 shardTree24 shardTree25) shardTree19)) shardTree12) shardTree9) shardTree7) shardTree6) shardTree5) shardTree4) shardTree3))) shardTree1)

private lemma checkTree_split_true (d : Nat) (m : Int) (l r : CertTree) (B : Box4)
    (hl : checkTree l (splitLeft (tighten1 B) d m) = true)
    (hr : checkTree r (splitRight (tighten1 B) d m) = true) :
    checkTree (CertTree.split d m l r) B = true := by
  simp [checkTree, hl, hr]

private lemma checkTree_box_eq {t : CertTree} {B B' : Box4}
    (hB : B = B') (ht : checkTree t B' = true) : checkTree t B = true :=
  hB ▸ ht

theorem rootCertTree_ok : checkTree rootCertTree rootBox = true := by
  unfold rootCertTree
  refine checkTree_split_true _ _ _ _ _ ?_ ?_
  ·
    refine checkTree_split_true _ _ _ _ _ ?_ ?_
    ·
      exact checkTree_box_eq (by decide) shardTree2_ok
    ·
      refine checkTree_split_true _ _ _ _ _ ?_ ?_
      ·
        refine checkTree_split_true _ _ _ _ _ ?_ ?_
        ·
          refine checkTree_split_true _ _ _ _ _ ?_ ?_
          ·
            refine checkTree_split_true _ _ _ _ _ ?_ ?_
            ·
              refine checkTree_split_true _ _ _ _ _ ?_ ?_
              ·
                refine checkTree_split_true _ _ _ _ _ ?_ ?_
                ·
                  refine checkTree_split_true _ _ _ _ _ ?_ ?_
                  ·
                    refine checkTree_split_true _ _ _ _ _ ?_ ?_
                    ·
                      exact checkTree_box_eq (by decide) shardTree22_ok
                    ·
                      exact checkTree_box_eq (by decide) shardTree23_ok
                  ·
                    exact checkTree_box_eq (by decide) shardTree15_ok
                ·
                  exact checkTree_box_eq (by decide) shardTree13_ok
              ·
                refine checkTree_split_true _ _ _ _ _ ?_ ?_
                ·
                  refine checkTree_split_true _ _ _ _ _ ?_ ?_
                  ·
                    refine checkTree_split_true _ _ _ _ _ ?_ ?_
                    ·
                      exact checkTree_box_eq (by decide) shardTree20_ok
                    ·
                      exact checkTree_box_eq (by decide) shardTree21_ok
                  ·
                    exact checkTree_box_eq (by decide) shardTree18_ok
                ·
                  exact checkTree_box_eq (by decide) shardTree16_ok
            ·
              exact checkTree_box_eq (by decide) shardTree11_ok
          ·
            exact checkTree_box_eq (by decide) shardTree10_ok
        ·
          exact checkTree_box_eq (by decide) shardTree8_ok
      ·
        refine checkTree_split_true _ _ _ _ _ ?_ ?_
        ·
          refine checkTree_split_true _ _ _ _ _ ?_ ?_
          ·
            refine checkTree_split_true _ _ _ _ _ ?_ ?_
            ·
              refine checkTree_split_true _ _ _ _ _ ?_ ?_
              ·
                refine checkTree_split_true _ _ _ _ _ ?_ ?_
                ·
                  refine checkTree_split_true _ _ _ _ _ ?_ ?_
                  ·
                    refine checkTree_split_true _ _ _ _ _ ?_ ?_
                    ·
                      refine checkTree_split_true _ _ _ _ _ ?_ ?_
                      ·
                        refine checkTree_split_true _ _ _ _ _ ?_ ?_
                        ·
                          refine checkTree_split_true _ _ _ _ _ ?_ ?_
                          ·
                            refine checkTree_split_true _ _ _ _ _ ?_ ?_
                            ·
                              exact checkTree_box_eq (by decide) shardTree26_ok
                            ·
                              exact checkTree_box_eq (by decide) shardTree27_ok
                          ·
                            exact checkTree_box_eq (by decide) shardTree17_ok
                        ·
                          exact checkTree_box_eq (by decide) shardTree14_ok
                      ·
                        refine checkTree_split_true _ _ _ _ _ ?_ ?_
                        ·
                          refine checkTree_split_true _ _ _ _ _ ?_ ?_
                          ·
                            exact checkTree_box_eq (by decide) shardTree24_ok
                          ·
                            exact checkTree_box_eq (by decide) shardTree25_ok
                        ·
                          exact checkTree_box_eq (by decide) shardTree19_ok
                    ·
                      exact checkTree_box_eq (by decide) shardTree12_ok
                  ·
                    exact checkTree_box_eq (by decide) shardTree9_ok
                ·
                  exact checkTree_box_eq (by decide) shardTree7_ok
              ·
                exact checkTree_box_eq (by decide) shardTree6_ok
            ·
              exact checkTree_box_eq (by decide) shardTree5_ok
          ·
            exact checkTree_box_eq (by decide) shardTree4_ok
        ·
          exact checkTree_box_eq (by decide) shardTree3_ok
  ·
    exact checkTree_box_eq (by decide) shardTree1_ok

end Order4
end GyiresConjecture20
