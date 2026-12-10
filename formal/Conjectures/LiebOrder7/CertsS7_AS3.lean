import Conjectures.LiebOrder7.CertsS7_S7T0
import Conjectures.LiebOrder7.CertsS7_S7T1
import Conjectures.LiebOrder7.CertsS7_S7T2
import Conjectures.LiebOrder7.CertsS7_S7T3
import Conjectures.LiebOrder7.CertsS7_S7T4

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5 LiebOrder6

namespace LiebOrder7

def c_S7_10_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (201963009075356572842052800 : ℤ))) (BT.node (BT.leaf (107713604840190172182428160 : ℤ)) (BT.leaf (80785203630142629136821120 : ℤ)))) (BT.node (BT.node (BT.leaf (33660501512559428807008800 : ℤ)) (BT.leaf (323140814520570516547284480 : ℤ))) (BT.node (BT.leaf (242355610890427887410463360 : ℤ)) (BT.leaf (161570407260285258273642240 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (6732100302511885761401760 : ℤ)) (BT.leaf (107713604840190172182428160 : ℤ))) (BT.node (BT.leaf (175034607865309029796445760 : ℤ)) (BT.leaf (94249404235166400659624640 : ℤ)))) (BT.node (BT.node (BT.leaf (40392601815071314568410560 : ℤ)) (BT.leaf (20196300907535657284205280 : ℤ))) (BT.node (BT.leaf (20196300907535657284205280 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_10_bt_0_items : List (ℕ × BT ℤ 4) := [(28050417927132857339174, t_S7_3_bt)]
private lemma c_S7_10_bt_0_eq : sumWeightedInt7 c_S7_10_bt_0_items = c_S7_10_bt_0 := by decide +kernel
lemma c_S7_10_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_10_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_10_bt_0_items c_S7_10_bt_0 c_S7_10_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_3_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_10_bt_1 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (249030839379932203844577600 : ℤ))) (BT.node (BT.leaf (42617677978239420046448640 : ℤ)) (BT.leaf (257460182711323953378151680 : ℤ)))) (BT.node (BT.node (BT.leaf (3922319192047969250210400 : ℤ)) (BT.leaf (240601496048540454311003520 : ℤ))) (BT.node (BT.leaf (95889775451038695104509440 : ℤ)) (BT.leaf (289423441195003518412988160 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (12059310049791813267207840 : ℤ)) (BT.leaf (80200498682846818103667840 : ℤ))) (BT.node (BT.leaf (88045137066942756604088640 : ℤ)) (BT.leaf (206413161401692783798128960 : ℤ)))) (BT.node (BT.node (BT.leaf (34773039594143481546027840 : ℤ)) (BT.leaf (130134981910893934944671520 : ℤ))) (BT.node (BT.leaf (36177930149375439801623520 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_10_bt_1_items : List (ℕ × BT ℤ 4) := [(140661091860619547785680, t_S7_4_bt), (835412491638075251897640, t_S7_69_bt), (9525279002461793252640, t_S7_70_bt), (2845192739699416131597600, t_S7_71_bt), (1771400459911510956921120, t_S7_72_bt), (2175860674037303240039640, t_S7_73_bt), (8593717676331298693420, t_S7_74_bt), (4500610204466323382400, t_S7_75_bt), (748805018621401693665, t_S7_76_bt), (79560953233201569805200, t_S7_77_bt), (8844154876349117770200, t_S7_78_bt), (184944648055357207861200, t_S7_79_bt), (7198258242110053346736480, t_S7_80_bt)]
private lemma c_S7_10_bt_1_eq : sumWeightedInt7 c_S7_10_bt_1_items = c_S7_10_bt_1 := by decide +kernel
lemma c_S7_10_nonneg_1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_10_bt_1.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_10_bt_1_items c_S7_10_bt_1 c_S7_10_bt_1_eq
    (forall_mem_cons_fast7 (t_S7_4_nonneg hA) (forall_mem_cons_fast7 (t_S7_69_nonneg hA) (forall_mem_cons_fast7 (t_S7_70_nonneg hA) (forall_mem_cons_fast7 (t_S7_71_nonneg hA) (forall_mem_cons_fast7 (t_S7_72_nonneg hA) (forall_mem_cons_fast7 (t_S7_73_nonneg hA) (forall_mem_cons_fast7 (t_S7_74_nonneg hA) (forall_mem_cons_fast7 (t_S7_75_nonneg hA) (forall_mem_cons_fast7 (t_S7_76_nonneg hA) (forall_mem_cons_fast7 (t_S7_77_nonneg hA) (forall_mem_cons_fast7 (t_S7_78_nonneg hA) (forall_mem_cons_fast7 (t_S7_79_nonneg hA) (forall_mem_cons_fast7 (t_S7_80_nonneg hA) (forall_mem_nil_fast7 _))))))))))))))

private def chunks_S7_10 : List (BT ℤ 4) :=
  [c_S7_10_bt_0, c_S7_10_bt_1]
private def targetBT_S7_10 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (6764907726829331650299456000 : ℤ))) (BT.node (BT.leaf (2254969242276443883433152000 : ℤ)) (BT.leaf (5073680795121998737724592000 : ℤ)))) (BT.node (BT.node (BT.leaf (563742310569110970858288000 : ℤ)) (BT.leaf (8456134658536664562874320000 : ℤ))) (BT.node (BT.leaf (5073680795121998737724592000 : ℤ)) (BT.leaf (6764907726829331650299456000 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (281871155284555485429144000 : ℤ)) (BT.leaf (2818711552845554854291440000 : ℤ))) (BT.node (BT.leaf (3946196173983776796008016000 : ℤ)) (BT.leaf (4509938484552887766866304000 : ℤ)))) (BT.node (BT.node (BT.leaf (1127484621138221941716576000 : ℤ)) (BT.leaf (2254969242276443883433152000 : ℤ))) (BT.node (BT.leaf (845613465853666456287432000 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_10 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨10, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨10, by decide⟩ 15 (by decide) (by decide) 671121798296560679593200 (by decide) chunks_S7_10 targetBT_S7_10 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_10, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact c_S7_10_nonneg_0 hA
  · exact c_S7_10_nonneg_1 hA

def c_S7_11_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (6597678095394016056892567200 : ℤ))) (BT.node (BT.leaf (3518761650876808563676035840 : ℤ)) (BT.leaf (2639071238157606422757026880 : ℤ)))) (BT.node (BT.node (BT.leaf (1099613015899002676148761200 : ℤ)) (BT.leaf (10556284952630425691028107520 : ℤ))) (BT.node (BT.leaf (7917213714472819268271080640 : ℤ)) (BT.leaf (5278142476315212845514053760 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (219922603179800535229752240 : ℤ)) (BT.leaf (3518761650876808563676035840 : ℤ))) (BT.node (BT.leaf (5717987682674813915973558240 : ℤ)) (BT.leaf (3078916444517207493216531360 : ℤ)))) (BT.node (BT.node (BT.leaf (1319535619078803211378513440 : ℤ)) (BT.leaf (659767809539401605689256720 : ℤ))) (BT.node (BT.leaf (659767809539401605689256720 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_11_bt_0_items : List (ℕ × BT ℤ 4) := [(916344179915835563457301, t_S7_3_bt)]
private lemma c_S7_11_bt_0_eq : sumWeightedInt7 c_S7_11_bt_0_items = c_S7_11_bt_0 := by decide +kernel
lemma c_S7_11_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_11_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_11_bt_0_items c_S7_11_bt_0 c_S7_11_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_3_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_11_bt_1 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (4572893240479550542772024640 : ℤ))) (BT.node (BT.leaf (-327169840627218106629009600 : ℤ)) (BT.leaf (5659067468491328765565241344 : ℤ)))) (BT.node (BT.node (BT.leaf (230216905038326680954166400 : ℤ)) (BT.leaf (4337810161867663108524681600 : ℤ))) (BT.node (BT.leaf (1657561716275952102869998080 : ℤ)) (BT.leaf (7488224764683148982674051200 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (258816168357638033327301696 : ℤ)) (BT.leaf (736694096122645379053332480 : ℤ))) (BT.node (BT.leaf (2260991842949162226644007360 : ℤ)) (BT.leaf (4900063081106768649401034240 : ℤ)))) (BT.node (BT.node (BT.leaf (276260286045992017144999680 : ℤ)) (BT.leaf (3329721953272586465619526080 : ℤ))) (BT.node (BT.leaf (1201994079772859494254841920 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_11_bt_1_items : List (ℕ × BT ℤ 4) := [(1180265281093162862135712, t_S7_4_bt), (18439216357420368760626664, t_S7_1_bt), (196331739878969325012335616, t_S7_81_bt), (28881095438102336730432, t_S7_82_bt), (14207327586554202202035456, t_S7_83_bt), (99029623139732575324416, t_S7_84_bt), (296491888961046983296880, t_S7_85_bt), (750012994858317716608704, t_S7_86_bt), (137937656896283042352864, t_S7_87_bt), (65647948088795242069440, t_S7_88_bt), (63462820182182563419622944, t_S7_89_bt), (211988389718127916106256, t_S7_90_bt), (667529692389388804175008, t_S7_91_bt)]
private lemma c_S7_11_bt_1_eq : sumWeightedInt7 c_S7_11_bt_1_items = c_S7_11_bt_1 := by decide +kernel
lemma c_S7_11_nonneg_1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_11_bt_1.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_11_bt_1_items c_S7_11_bt_1 c_S7_11_bt_1_eq
    (forall_mem_cons_fast7 (t_S7_4_nonneg hA) (forall_mem_cons_fast7 (t_S7_1_nonneg hA) (forall_mem_cons_fast7 (t_S7_81_nonneg hA) (forall_mem_cons_fast7 (t_S7_82_nonneg hA) (forall_mem_cons_fast7 (t_S7_83_nonneg hA) (forall_mem_cons_fast7 (t_S7_84_nonneg hA) (forall_mem_cons_fast7 (t_S7_85_nonneg hA) (forall_mem_cons_fast7 (t_S7_86_nonneg hA) (forall_mem_cons_fast7 (t_S7_87_nonneg hA) (forall_mem_cons_fast7 (t_S7_88_nonneg hA) (forall_mem_cons_fast7 (t_S7_89_nonneg hA) (forall_mem_cons_fast7 (t_S7_90_nonneg hA) (forall_mem_cons_fast7 (t_S7_91_nonneg hA) (forall_mem_nil_fast7 _))))))))))))))

private def chunks_S7_11 : List (BT ℤ 4) :=
  [c_S7_11_bt_0, c_S7_11_bt_1]
private def targetBT_S7_11 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (156387998702229932395304285760 : ℤ))) (BT.node (BT.leaf (44682285343494266398658367360 : ℤ)) (BT.leaf (116173941893085092636511755136 : ℤ)))) (BT.node (BT.node (BT.leaf (18617618893122610999440986400 : ℤ)) (BT.leaf (208517331602973243193739047680 : ℤ))) (BT.node (BT.leaf (134046856030482799195975102080 : ℤ)) (BT.leaf (178729141373977065594633469440 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (6702342801524139959798755104 : ℤ)) (BT.leaf (59576380457992355198211156480 : ℤ))) (BT.node (BT.leaf (111705713358735665996645918400 : ℤ)) (BT.leaf (111705713358735665996645918400 : ℤ)))) (BT.node (BT.node (BT.leaf (22341142671747133199329183680 : ℤ)) (BT.leaf (55852856679367832998322959200 : ℤ))) (BT.node (BT.leaf (26064666450371655399217380960 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_11 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨11, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨11, by decide⟩ 14 (by decide) (by decide) 17731065612497724761372368 (by decide) chunks_S7_11 targetBT_S7_11 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_11, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact c_S7_11_nonneg_0 hA
  · exact c_S7_11_nonneg_1 hA

def c_S7_12_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (207235424070070345900800 : ℤ))) (BT.node (BT.leaf (110525559504037517813760 : ℤ)) (BT.leaf (82894169628028138360320 : ℤ)))) (BT.node (BT.node (BT.leaf (34539237345011724316800 : ℤ)) (BT.leaf (331576678512112553441280 : ℤ))) (BT.node (BT.leaf (248682508884084415080960 : ℤ)) (BT.leaf (165788339256056276720640 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (6907847469002344863360 : ℤ)) (BT.leaf (110525559504037517813760 : ℤ))) (BT.node (BT.leaf (179604034194060966447360 : ℤ)) (BT.leaf (96709864566032828087040 : ℤ)))) (BT.node (BT.node (BT.leaf (41447084814014069180160 : ℤ)) (BT.leaf (20723542407007034590080 : ℤ))) (BT.node (BT.leaf (20723542407007034590080 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_12_bt_0_items : List (ℕ × BT ℤ 4) := [(28782697787509770264, t_S7_3_bt)]
private lemma c_S7_12_bt_0_eq : sumWeightedInt7 c_S7_12_bt_0_items = c_S7_12_bt_0 := by decide +kernel
lemma c_S7_12_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_12_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_12_bt_0_items c_S7_12_bt_0 c_S7_12_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_3_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_12_bt_1 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (337363087094232767292960 : ℤ))) (BT.node (BT.leaf (71007277550730186584160 : ℤ)) (BT.leaf (383904554227088815805760 : ℤ)))) (BT.node (BT.node (BT.leaf (17327287527779048368320 : ℤ)) (BT.leaf (342688144834167491465280 : ℤ))) (BT.node (BT.leaf (218116214971032539085120 : ℤ)) (BT.leaf (456609959217432995500800 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (19025414967393041479200 : ℤ)) (BT.leaf (148807064859916345611840 : ℤ))) (BT.node (BT.leaf (183461639915474442348480 : ℤ)) (BT.leaf (266355809543502580708800 : ℤ)))) (BT.node (BT.node (BT.leaf (36352702495172089847520 : ℤ)) (BT.leaf (134876032211365283465280 : ℤ))) (BT.node (BT.leaf (83009507338574510780160 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_12_bt_1_items : List (ℕ × BT ℤ 4) := [(363069080624672404380, t_S7_4_bt), (785201748424229156925, t_S7_1_bt), (490885570702853860, t_S7_92_bt), (1952867242728206551800, t_S7_93_bt), (4695446930609923575, t_S7_94_bt), (151094895251514678630, t_S7_95_bt), (2967451284062690130, t_S7_96_bt), (24517865135060048160, t_S7_97_bt), (321534995369250503070, t_S7_98_bt), (992449444659643620, t_S7_99_bt), (2407407988276982099160, t_S7_100_bt), (14488940156526182656080, t_S7_101_bt), (100811562043150017720, t_S7_102_bt)]
private lemma c_S7_12_bt_1_eq : sumWeightedInt7 c_S7_12_bt_1_items = c_S7_12_bt_1 := by decide +kernel
lemma c_S7_12_nonneg_1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_12_bt_1.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_12_bt_1_items c_S7_12_bt_1 c_S7_12_bt_1_eq
    (forall_mem_cons_fast7 (t_S7_4_nonneg hA) (forall_mem_cons_fast7 (t_S7_1_nonneg hA) (forall_mem_cons_fast7 (t_S7_92_nonneg hA) (forall_mem_cons_fast7 (t_S7_93_nonneg hA) (forall_mem_cons_fast7 (t_S7_94_nonneg hA) (forall_mem_cons_fast7 (t_S7_95_nonneg hA) (forall_mem_cons_fast7 (t_S7_96_nonneg hA) (forall_mem_cons_fast7 (t_S7_97_nonneg hA) (forall_mem_cons_fast7 (t_S7_98_nonneg hA) (forall_mem_cons_fast7 (t_S7_99_nonneg hA) (forall_mem_cons_fast7 (t_S7_100_nonneg hA) (forall_mem_cons_fast7 (t_S7_101_nonneg hA) (forall_mem_cons_fast7 (t_S7_102_nonneg hA) (forall_mem_nil_fast7 _))))))))))))))

private def chunks_S7_12 : List (BT ℤ 4) :=
  [c_S7_12_bt_0, c_S7_12_bt_1]
private def targetBT_S7_12 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (7624379156300243584712640 : ℤ))) (BT.node (BT.leaf (2541459718766747861570880 : ℤ)) (BT.leaf (6535182133971637358325120 : ℤ)))) (BT.node (BT.node (BT.leaf (726131348219070817591680 : ℤ)) (BT.leaf (9439707526847920628691840 : ℤ))) (BT.node (BT.leaf (6535182133971637358325120 : ℤ)) (BT.leaf (8713576178628849811100160 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (363065674109535408795840 : ℤ)) (BT.leaf (3630656741095354087958400 : ℤ))) (BT.node (BT.leaf (5082919437533495723141760 : ℤ)) (BT.leaf (5082919437533495723141760 : ℤ)))) (BT.node (BT.node (BT.leaf (1089197022328606226387520 : ℤ)) (BT.leaf (2178394044657212452775040 : ℤ))) (BT.node (BT.leaf (1452262696438141635183360 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_12 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨12, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨12, by decide⟩ 14 (by decide) (by decide) 864442081213179544752 (by decide) chunks_S7_12 targetBT_S7_12 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_12, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact c_S7_12_nonneg_0 hA
  · exact c_S7_12_nonneg_1 hA

def c_S7_13_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (305035087848608935682221744800 : ℤ))) (BT.node (BT.leaf (162685380185924765697184930560 : ℤ)) (BT.leaf (122014035139443574272888697920 : ℤ)))) (BT.node (BT.node (BT.leaf (50839181308101489280370290800 : ℤ)) (BT.leaf (488056140557774297091554791680 : ℤ))) (BT.node (BT.leaf (366042105418330722818666093760 : ℤ)) (BT.leaf (244028070278887148545777395840 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (10167836261620297856074058160 : ℤ)) (BT.leaf (162685380185924765697184930560 : ℤ))) (BT.node (BT.leaf (264363742802127744257925512160 : ℤ)) (BT.leaf (142349707662684169985036814240 : ℤ)))) (BT.node (BT.node (BT.leaf (61007017569721787136444348960 : ℤ)) (BT.leaf (30503508784860893568222174480 : ℤ))) (BT.node (BT.leaf (30503508784860893568222174480 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_13_bt_0_items : List (ℕ × BT ℤ 4) := [(42365984423417907733641909, t_S7_3_bt)]
private lemma c_S7_13_bt_0_eq : sumWeightedInt7 c_S7_13_bt_0_items = c_S7_13_bt_0 := by decide +kernel
lemma c_S7_13_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_13_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_13_bt_0_items c_S7_13_bt_0 c_S7_13_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_3_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_13_bt_1 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (286901387790364052392351546560 : ℤ))) (BT.node (BT.leaf (34528671104017534379906050560 : ℤ)) (BT.leaf (402414883499535913555706169600 : ℤ)))) (BT.node (BT.node (BT.leaf (-7633251089114101250788696320 : ℤ)) (BT.leaf (322904525049418928566799343360 : ℤ))) (BT.node (BT.leaf (90298412062712747530435345920 : ℤ)) (BT.leaf (503974664203019271955029045120 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (7170810713879485309723063680 : ℤ)) (BT.leaf (102006218281246228060734558720 : ℤ))) (BT.node (BT.leaf (129270923992413643287768158400 : ℤ)) (BT.leaf (278515024089234684632705346240 : ℤ)))) (BT.node (BT.node (BT.leaf (-472095986374624753863026880 : ℤ)) (BT.leaf (174934328060181013921664194560 : ℤ))) (BT.node (BT.leaf (61779156132611684279249710080 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_13_bt_1_items : List (ℕ × BT ℤ 4) := [(297244386714279623235368640, t_S7_4_bt), (2029621161722623993163688360, t_S7_1_bt), (4715192306426258266591200, t_S7_5_bt), (13710070005735734315026560, t_S7_103_bt)]
private lemma c_S7_13_bt_1_eq : sumWeightedInt7 c_S7_13_bt_1_items = c_S7_13_bt_1 := by decide +kernel
lemma c_S7_13_nonneg_1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_13_bt_1.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_13_bt_1_items c_S7_13_bt_1 c_S7_13_bt_1_eq
    (forall_mem_cons_fast7 (t_S7_4_nonneg hA) (forall_mem_cons_fast7 (t_S7_1_nonneg hA) (forall_mem_cons_fast7 (t_S7_5_nonneg hA) (forall_mem_cons_fast7 (t_S7_103_nonneg hA) (forall_mem_nil_fast7 _)))))

def c_S7_13_bt_2 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (-827747838205655606632084320 : ℤ))) (BT.node (BT.leaf (1103663784274207475509445760 : ℤ)) (BT.leaf (-1655495676411311213264168640 : ℤ)))) (BT.node (BT.node (BT.leaf (-413873919102827803316042160 : ℤ)) (BT.leaf (0 : ℤ))) (BT.node (BT.leaf (-1655495676411311213264168640 : ℤ)) (BT.leaf (3310991352822622426528337280 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (137957973034275934438680720 : ℤ)) (BT.leaf (0 : ℤ))) (BT.node (BT.leaf (1931411622479863082141530080 : ℤ)) (BT.leaf (-1931411622479863082141530080 : ℤ)))) (BT.node (BT.node (BT.leaf (-827747838205655606632084320 : ℤ)) (BT.leaf (413873919102827803316042160 : ℤ))) (BT.node (BT.leaf (413873919102827803316042160 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_13_bt_2_items : List (ℕ × BT ℤ 4) := [(574824887642816393494503, t_S7_104_bt)]
private lemma c_S7_13_bt_2_eq : sumWeightedInt7 c_S7_13_bt_2_items = c_S7_13_bt_2 := by decide +kernel
lemma c_S7_13_nonneg_2 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_13_bt_2.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_13_bt_2_items c_S7_13_bt_2 c_S7_13_bt_2_eq
    (forall_mem_cons_fast7 (t_S7_104_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_13_bt_3 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (165369664703330069958248104320 : ℤ))) (BT.node (BT.leaf (137894903816493449081261489280 : ℤ)) (BT.leaf (-18454494626503241664537824640 : ℤ)))) (BT.node (BT.node (BT.leaf (-765478938545815647032812800 : ℤ)) (BT.leaf (197677191064936644243231613440 : ℤ))) (BT.node (BT.leaf (49633906531432775814955603200 : ℤ)) (BT.leaf (257324130837400826974250970240 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (24549972412804685478996936960 : ℤ)) (BT.leaf (71521020423538962875942426880 : ℤ))) (BT.node (BT.leaf (192806004641721173481423152640 : ℤ)) (BT.leaf (1332453483948454256726764800 : ℤ)))) (BT.node (BT.node (BT.leaf (24345980977535982382516241280 : ℤ)) (BT.leaf (88334330765226476761426765440 : ℤ))) (BT.node (BT.leaf (33383193247440828086910291840 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_13_bt_3_items : List (ℕ × BT ℤ 4) := [(76736455321567582108728160, t_S7_105_bt), (1098232770273696406539327360, t_S7_106_bt), (482967211354106809039093440, t_S7_107_bt), (500068432115615120740584000, t_S7_108_bt), (35097866167471030763687040, t_S7_109_bt), (1002394895966040865768800, t_S7_110_bt), (4782007563002267748174560, t_S7_111_bt), (2259472249005875799900720, t_S7_112_bt)]
private lemma c_S7_13_bt_3_eq : sumWeightedInt7 c_S7_13_bt_3_items = c_S7_13_bt_3 := by decide +kernel
lemma c_S7_13_nonneg_3 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_13_bt_3.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_13_bt_3_items c_S7_13_bt_3 c_S7_13_bt_3_eq
    (forall_mem_cons_fast7 (t_S7_105_nonneg hA) (forall_mem_cons_fast7 (t_S7_106_nonneg hA) (forall_mem_cons_fast7 (t_S7_107_nonneg hA) (forall_mem_cons_fast7 (t_S7_108_nonneg hA) (forall_mem_cons_fast7 (t_S7_109_nonneg hA) (forall_mem_cons_fast7 (t_S7_110_nonneg hA) (forall_mem_cons_fast7 (t_S7_111_nonneg hA) (forall_mem_cons_fast7 (t_S7_112_nonneg hA) (forall_mem_nil_fast7 _)))))))))

private def chunks_S7_13 : List (BT ℤ 4) :=
  [c_S7_13_bt_0, c_S7_13_bt_1, c_S7_13_bt_2, c_S7_13_bt_3]
private def targetBT_S7_13 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (4538870355024584414557135868160 : ℤ))) (BT.node (BT.leaf (2017275713344259739803171496960 : ℤ)) (BT.leaf (3025913570016389609704757245440 : ℤ)))) (BT.node (BT.node (BT.leaf (252159464168032467475396437120 : ℤ)) (BT.leaf (6051827140032779219409514490880 : ℤ))) (BT.node (BT.leaf (3025913570016389609704757245440 : ℤ)) (BT.leaf (6051827140032779219409514490880 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (252159464168032467475396437120 : ℤ)) (BT.leaf (2017275713344259739803171496960 : ℤ))) (BT.node (BT.leaf (3530232498352454544655550119680 : ℤ)) (BT.leaf (2521594641680324674753964371200 : ℤ)))) (BT.node (BT.node (BT.leaf (504318928336064934950792874240 : ℤ)) (BT.leaf (1765116249176227272327775059840 : ℤ))) (BT.node (BT.leaf (756478392504097402426189311360 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_13 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨13, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨13, by decide⟩ 6 (by decide) (by decide) 1200759353181106987978078272 (by decide) chunks_S7_13 targetBT_S7_13 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_13, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact c_S7_13_nonneg_0 hA
  · exact c_S7_13_nonneg_1 hA
  · exact c_S7_13_nonneg_2 hA
  · exact c_S7_13_nonneg_3 hA

def c_S7_14_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (301741990537118231528064 : ℤ))) (BT.node (BT.leaf (4039739590055166788145264 : ℤ)) (BT.leaf (8343556473037481163939744 : ℤ)))) (BT.node (BT.node (BT.leaf (-1949434277235148267200 : ℤ)) (BT.leaf (14214410313353455560956328 : ℤ))) (BT.node (BT.leaf (192493380777898989035520 : ℤ)) (BT.leaf (409775722016490461923200 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (312548602515094159695936 : ℤ)) (BT.leaf (202720874446533606299136 : ℤ))) (BT.node (BT.leaf (6660212059306588894884864 : ℤ)) (BT.leaf (7533081998251114620933072 : ℤ)))) (BT.node (BT.node (BT.leaf (36536783822422209196416 : ℤ)) (BT.leaf (66863523105091588494528 : ℤ))) (BT.node (BT.leaf (2097223812530239579322136 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_14_bt_0_items : List (ℕ × BT ℤ 4) := [(3243530645299511153496, t_S7_113_bt), (8122642821813117780, t_S7_114_bt), (607439139923506048704, t_S7_115_bt), (38662951777313965416770, t_S7_116_bt), (99784112704553819164077, t_S7_117_bt)]
private lemma c_S7_14_bt_0_eq : sumWeightedInt7 c_S7_14_bt_0_items = c_S7_14_bt_0 := by decide +kernel
lemma c_S7_14_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_14_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_14_bt_0_items c_S7_14_bt_0 c_S7_14_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_113_nonneg hA) (forall_mem_cons_fast7 (t_S7_114_nonneg hA) (forall_mem_cons_fast7 (t_S7_115_nonneg hA) (forall_mem_cons_fast7 (t_S7_116_nonneg hA) (forall_mem_cons_fast7 (t_S7_117_nonneg hA) (forall_mem_nil_fast7 _))))))

def c_S7_14_bt_1 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (-301741990537118231528064 : ℤ))) (BT.node (BT.leaf (-267957815823059476265424 : ℤ)) (BT.leaf (708719785119576384571872 : ℤ)))) (BT.node (BT.node (BT.leaf (1949434277235148267200 : ℤ)) (BT.leaf (872716783574973686563032 : ℤ))) (BT.node (BT.leaf (-192493380777898989035520 : ℤ)) (BT.leaf (-409775722016490461923200 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (64629574908116571492048 : ℤ)) (BT.leaf (-202720874446533606299136 : ℤ))) (BT.node (BT.leaf (883351489157625728874816 : ℤ)) (BT.leaf (10481550213100002826608 : ℤ)))) (BT.node (BT.node (BT.leaf (-36536783822422209196416 : ℤ)) (BT.leaf (-66863523105091588494528 : ℤ))) (BT.node (BT.leaf (-211332925414185923382216 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_14_bt_1_items : List (ℕ × BT ℤ 4) := [(251888832607761897912, t_S7_118_bt), (13073395006091983682, t_S7_119_bt), (714147047950975747108, t_S7_120_bt), (91069244487102889333508, t_S7_121_bt), (1442390799159077243112, t_S7_122_bt), (3003648636362747055228, t_S7_123_bt), (28202448488088737226, t_S7_124_bt), (37104500408790092733, t_S7_125_bt), (156822991601619706272, t_S7_126_bt)]
private lemma c_S7_14_bt_1_eq : sumWeightedInt7 c_S7_14_bt_1_items = c_S7_14_bt_1 := by decide +kernel
lemma c_S7_14_nonneg_1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_14_bt_1.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_14_bt_1_items c_S7_14_bt_1 c_S7_14_bt_1_eq
    (forall_mem_cons_fast7 (t_S7_118_nonneg hA) (forall_mem_cons_fast7 (t_S7_119_nonneg hA) (forall_mem_cons_fast7 (t_S7_120_nonneg hA) (forall_mem_cons_fast7 (t_S7_121_nonneg hA) (forall_mem_cons_fast7 (t_S7_122_nonneg hA) (forall_mem_cons_fast7 (t_S7_123_nonneg hA) (forall_mem_cons_fast7 (t_S7_124_nonneg hA) (forall_mem_cons_fast7 (t_S7_125_nonneg hA) (forall_mem_cons_fast7 (t_S7_126_nonneg hA) (forall_mem_nil_fast7 _))))))))))

private def chunks_S7_14 : List (BT ℤ 4) :=
  [c_S7_14_bt_0, c_S7_14_bt_1]
private def targetBT_S7_14 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.zero (0 : ℤ) 1) (BT.node (BT.leaf (3771781774232107311879840 : ℤ)) (BT.leaf (9052276258157057548511616 : ℤ)))) (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (15087127096928429247519360 : ℤ))) (BT.zero (0 : ℤ) 1))) (BT.node (BT.node (BT.node (BT.leaf (377178177423210731187984 : ℤ)) (BT.leaf (0 : ℤ))) (BT.node (BT.leaf (7543563548464214623759680 : ℤ)) (BT.leaf (7543563548464214623759680 : ℤ)))) (BT.node (BT.zero (0 : ℤ) 1) (BT.node (BT.leaf (1885890887116053655939920 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_14 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨14, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨14, by decide⟩ 1 (by decide) (by decide) 8980432795790731694952 (by decide) chunks_S7_14 targetBT_S7_14 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_14, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact c_S7_14_nonneg_0 hA
  · exact c_S7_14_nonneg_1 hA

end LiebOrder7
