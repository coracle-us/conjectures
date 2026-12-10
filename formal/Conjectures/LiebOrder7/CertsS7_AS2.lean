import Conjectures.LiebOrder7.CertsS7_S7T0
import Conjectures.LiebOrder7.CertsS7_S7T1
import Conjectures.LiebOrder7.CertsS7_S7T2
import Conjectures.LiebOrder7.CertsS7_S7T3
import Conjectures.LiebOrder7.CertsS7_S7T4

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5 LiebOrder6

namespace LiebOrder7

def c_S7_05_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (1001520466446528149322801600 : ℤ))) (BT.node (BT.leaf (534144248771481679638827520 : ℤ)) (BT.leaf (400608186578611259729120640 : ℤ)))) (BT.node (BT.node (BT.leaf (166920077741088024887133600 : ℤ)) (BT.leaf (1602432746314445038916482560 : ℤ))) (BT.node (BT.leaf (1201824559735833779187361920 : ℤ)) (BT.leaf (801216373157222519458241280 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (33384015548217604977426720 : ℤ)) (BT.leaf (534144248771481679638827520 : ℤ))) (BT.node (BT.leaf (867984404253657729413094720 : ℤ)) (BT.leaf (467376217675046469683974080 : ℤ)))) (BT.node (BT.node (BT.leaf (200304093289305629864560320 : ℤ)) (BT.leaf (100152046644652814932280160 : ℤ))) (BT.node (BT.leaf (100152046644652814932280160 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_05_bt_0_items : List (ℕ × BT ℤ 4) := [(139100064784240020739278, t_S7_3_bt)]
private lemma c_S7_05_bt_0_eq : sumWeightedInt7 c_S7_05_bt_0_items = c_S7_05_bt_0 := by decide +kernel
lemma c_S7_05_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_05_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_05_bt_0_items c_S7_05_bt_0 c_S7_05_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_3_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_05_bt_1 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (506659834024434278184035520 : ℤ))) (BT.node (BT.leaf (-1845319193494940518767360 : ℤ)) (BT.leaf (841422649103357798217686400 : ℤ)))) (BT.node (BT.node (BT.leaf (10512898784907554819553120 : ℤ)) (BT.leaf (408474320980171531092633600 : ℤ))) (BT.node (BT.leaf (40206275946135278759445120 : ℤ)) (BT.leaf (973113392102733277608625920 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (10974228583281289949244960 : ℤ)) (BT.leaf (175587657332500639187919360 : ℤ))) (BT.node (BT.leaf (196613454902315748827025600 : ℤ)) (BT.leaf (597221641480927008556146240 : ℤ)))) (BT.node (BT.node (BT.leaf (65845371499687739695469760 : ℤ)) (BT.leaf (432146882933333924187780000 : ℤ))) (BT.node (BT.leaf (151211336767174256318859360 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_05_bt_1_items : List (ℕ × BT ℤ 4) := [(297195102061327317032640, t_S7_4_bt), (1971377384857662711889700, t_S7_1_bt), (3743909823685026645140, t_S7_16_bt), (8291263957119898019328960, t_S7_17_bt), (6516724105402280495973000, t_S7_18_bt), (6287560610603220965870880, t_S7_19_bt), (89586822588151140972720, t_S7_20_bt), (187249319945872760272320, t_S7_21_bt), (2664531212278659399715, t_S7_22_bt), (185996581850697422678640, t_S7_23_bt), (2799133356171044437740, t_S7_24_bt), (5957786914769454840465, t_S7_25_bt), (3725618106603118151400, t_S7_26_bt)]
private lemma c_S7_05_bt_1_eq : sumWeightedInt7 c_S7_05_bt_1_items = c_S7_05_bt_1 := by decide +kernel
lemma c_S7_05_nonneg_1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_05_bt_1.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_05_bt_1_items c_S7_05_bt_1 c_S7_05_bt_1_eq
    (forall_mem_cons_fast7 (t_S7_4_nonneg hA) (forall_mem_cons_fast7 (t_S7_1_nonneg hA) (forall_mem_cons_fast7 (t_S7_16_nonneg hA) (forall_mem_cons_fast7 (t_S7_17_nonneg hA) (forall_mem_cons_fast7 (t_S7_18_nonneg hA) (forall_mem_cons_fast7 (t_S7_19_nonneg hA) (forall_mem_cons_fast7 (t_S7_20_nonneg hA) (forall_mem_cons_fast7 (t_S7_21_nonneg hA) (forall_mem_cons_fast7 (t_S7_22_nonneg hA) (forall_mem_cons_fast7 (t_S7_23_nonneg hA) (forall_mem_cons_fast7 (t_S7_24_nonneg hA) (forall_mem_cons_fast7 (t_S7_25_nonneg hA) (forall_mem_cons_fast7 (t_S7_26_nonneg hA) (forall_mem_nil_fast7 _))))))))))))))

private def chunks_S7_05 : List (BT ℤ 4) :=
  [c_S7_05_bt_0, c_S7_05_bt_1]
private def targetBT_S7_05 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (52786310516483684962739299200 : ℤ))) (BT.node (BT.leaf (18630462535229535869202105600 : ℤ)) (BT.leaf (43471079248868917028138246400 : ℤ)))) (BT.node (BT.node (BT.leaf (6210154178409845289734035200 : ℤ)) (BT.leaf (70381747355311579950319065600 : ℤ))) (BT.node (BT.leaf (43471079248868917028138246400 : ℤ)) (BT.leaf (62101541784098452897340352000 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (1552538544602461322433508800 : ℤ)) (BT.leaf (24840616713639381158936140800 : ℤ))) (BT.node (BT.leaf (37260925070459071738404211200 : ℤ)) (BT.leaf (37260925070459071738404211200 : ℤ)))) (BT.node (BT.node (BT.leaf (9315231267614767934601052800 : ℤ)) (BT.leaf (18630462535229535869202105600 : ℤ))) (BT.node (BT.leaf (8797718419413947493789883200 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_05 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨5, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨5, by decide⟩ 35 (by decide) (by decide) 2464346896194383051481760 (by decide) chunks_S7_05 targetBT_S7_05 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_05, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact c_S7_05_nonneg_0 hA
  · exact c_S7_05_nonneg_1 hA

def c_S7_06_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (35289183837751200 : ℤ))) (BT.node (BT.leaf (18820898046800640 : ℤ)) (BT.leaf (14115673535100480 : ℤ)))) (BT.node (BT.node (BT.leaf (5881530639625200 : ℤ)) (BT.leaf (56462694140401920 : ℤ))) (BT.node (BT.leaf (42347020605301440 : ℤ)) (BT.leaf (28231347070200960 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (1176306127925040 : ℤ)) (BT.leaf (18820898046800640 : ℤ))) (BT.node (BT.leaf (30583959326051040 : ℤ)) (BT.leaf (16468285790950560 : ℤ)))) (BT.node (BT.node (BT.leaf (7057836767550240 : ℤ)) (BT.leaf (3528918383775120 : ℤ))) (BT.node (BT.leaf (3528918383775120 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_06_bt_0_items : List (ℕ × BT ℤ 4) := [(4901275533021, t_S7_3_bt)]
private lemma c_S7_06_bt_0_eq : sumWeightedInt7 c_S7_06_bt_0_items = c_S7_06_bt_0 := by decide +kernel
lemma c_S7_06_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_06_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_06_bt_0_items c_S7_06_bt_0 c_S7_06_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_3_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_06_bt_1 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (28097841958741800 : ℤ))) (BT.node (BT.leaf (2035934809851600 : ℤ)) (BT.leaf (17472283193980440 : ℤ)))) (BT.node (BT.node (BT.leaf (-15366511344240 : ℤ)) (BT.leaf (39522254604187320 : ℤ))) (BT.node (BT.leaf (21486771488337120 : ℤ)) (BT.leaf (38632529110578480 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (322696738229040 : ℤ)) (BT.leaf (16318518565325760 : ℤ))) (BT.node (BT.leaf (22316563100926080 : ℤ)) (BT.leaf (25810937856035640 : ℤ)))) (BT.node (BT.node (BT.leaf (1546759002509280 : ℤ)) (BT.leaf (5127053791109040 : ℤ))) (BT.node (BT.leaf (4233345932077920 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_06_bt_1_items : List (ℕ × BT ℤ 4) := [(54420928623180, t_S7_4_bt), (320135653005, t_S7_27_bt)]
private lemma c_S7_06_bt_1_eq : sumWeightedInt7 c_S7_06_bt_1_items = c_S7_06_bt_1 := by decide +kernel
lemma c_S7_06_nonneg_1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_06_bt_1.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_06_bt_1_items c_S7_06_bt_1 c_S7_06_bt_1_eq
    (forall_mem_cons_fast7 (t_S7_4_nonneg hA) (forall_mem_cons_fast7 (t_S7_27_nonneg hA) (forall_mem_nil_fast7 _)))

def c_S7_06_bt_2 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (31340902149459000 : ℤ))) (BT.node (BT.leaf (10719143125331760 : ℤ)) (BT.leaf (44194385627680680 : ℤ)))) (BT.node (BT.node (BT.leaf (3606628666314240 : ℤ)) (BT.leaf (30318955183346760 : ℤ))) (BT.node (BT.leaf (11948550263123040 : ℤ)) (BT.leaf (46809637354362960 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (1658594732044320 : ℤ)) (BT.leaf (2751754566254400 : ℤ))) (BT.node (BT.leaf (10251429536990880 : ℤ)) (BT.leaf (20872728316981800 : ℤ)))) (BT.node (BT.node (BT.leaf (10340989819130880 : ℤ)) (BT.leaf (19762406208901440 : ℤ))) (BT.node (BT.leaf (8025723675138960 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_06_bt_2_items : List (ℕ × BT ℤ 4) := [(58731624350, t_S7_28_bt), (343738001385660, t_S7_29_bt), (1382400636750, t_S7_30_bt), (81547427023650, t_S7_31_bt), (207861128744115, t_S7_32_bt), (2084569606770, t_S7_33_bt), (101254296122280, t_S7_34_bt), (188988291166920, t_S7_35_bt), (1993318108963755, t_S7_36_bt), (326231633133315, t_S7_37_bt), (36974394356970, t_S7_38_bt)]
private lemma c_S7_06_bt_2_eq : sumWeightedInt7 c_S7_06_bt_2_items = c_S7_06_bt_2 := by decide +kernel
lemma c_S7_06_nonneg_2 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_06_bt_2.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_06_bt_2_items c_S7_06_bt_2 c_S7_06_bt_2_eq
    (forall_mem_cons_fast7 (t_S7_28_nonneg hA) (forall_mem_cons_fast7 (t_S7_29_nonneg hA) (forall_mem_cons_fast7 (t_S7_30_nonneg hA) (forall_mem_cons_fast7 (t_S7_31_nonneg hA) (forall_mem_cons_fast7 (t_S7_32_nonneg hA) (forall_mem_cons_fast7 (t_S7_33_nonneg hA) (forall_mem_cons_fast7 (t_S7_34_nonneg hA) (forall_mem_cons_fast7 (t_S7_35_nonneg hA) (forall_mem_cons_fast7 (t_S7_36_nonneg hA) (forall_mem_cons_fast7 (t_S7_37_nonneg hA) (forall_mem_cons_fast7 (t_S7_38_nonneg hA) (forall_mem_nil_fast7 _))))))))))))

private def chunks_S7_06 : List (BT ℤ 4) :=
  [c_S7_06_bt_0, c_S7_06_bt_1, c_S7_06_bt_2]
private def targetBT_S7_06 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (1894558558919040000 : ℤ))) (BT.node (BT.leaf (631519519639680000 : ℤ)) (BT.leaf (1515646847135232000 : ℤ)))) (BT.node (BT.node (BT.leaf (189455855891904000 : ℤ)) (BT.leaf (2526078078558720000 : ℤ))) (BT.node (BT.leaf (1515646847135232000 : ℤ)) (BT.leaf (2273470270702848000 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (63151951963968000 : ℤ)) (BT.leaf (757823423567616000 : ℤ))) (BT.node (BT.leaf (1263039039279360000 : ℤ)) (BT.leaf (1263039039279360000 : ℤ)))) (BT.node (BT.node (BT.leaf (378911711783808000 : ℤ)) (BT.leaf (568367567675712000 : ℤ))) (BT.node (BT.leaf (315759759819840000 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_06 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨6, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨6, by decide⟩ 20 (by decide) (by decide) 150361790390400 (by decide) chunks_S7_06 targetBT_S7_06 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_06, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact c_S7_06_nonneg_0 hA
  · exact c_S7_06_nonneg_1 hA
  · exact c_S7_06_nonneg_2 hA

def c_S7_07_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (4023408164538509632859488761600 : ℤ))) (BT.node (BT.leaf (2145817687753871804191727339520 : ℤ)) (BT.leaf (1609363265815403853143795504640 : ℤ)))) (BT.node (BT.node (BT.leaf (670568027423084938809914793600 : ℤ)) (BT.leaf (6437453063261615412575182018560 : ℤ))) (BT.node (BT.leaf (4828089797446211559431386513920 : ℤ)) (BT.leaf (3218726531630807706287591009280 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (134113605484616987761982958720 : ℤ)) (BT.leaf (2145817687753871804191727339520 : ℤ))) (BT.node (BT.leaf (3486953742600041681811556926720 : ℤ)) (BT.leaf (1877590476784637828667761422080 : ℤ)))) (BT.node (BT.node (BT.leaf (804681632907701926571897752320 : ℤ)) (BT.leaf (402340816453850963285948876160 : ℤ))) (BT.node (BT.leaf (402340816453850963285948876160 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_07_bt_0_items : List (ℕ × BT ℤ 4) := [(558806689519237449008262328, t_S7_3_bt)]
private lemma c_S7_07_bt_0_eq : sumWeightedInt7 c_S7_07_bt_0_items = c_S7_07_bt_0 := by decide +kernel
lemma c_S7_07_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_07_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_07_bt_0_items c_S7_07_bt_0 c_S7_07_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_3_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_07_bt_1 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (3545425297108749987721525495680 : ℤ))) (BT.node (BT.leaf (377126799461881402668610746240 : ℤ)) (BT.leaf (3895242888109875870915123955200 : ℤ)))) (BT.node (BT.node (BT.leaf (246866331564461681866571783040 : ℤ)) (BT.leaf (3195607706107624104527927036160 : ℤ))) (BT.node (BT.leaf (676516356479068164627532945920 : ℤ)) (BT.leaf (5038182699257111879800788180480 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (95244984262269667407138685440 : ℤ)) (BT.leaf (1065202568702541368175975678720 : ℤ))) (BT.node (BT.leaf (1100218052337691421570875956480 : ℤ)) (BT.leaf (3168298497646868585052914749440 : ℤ)))) (BT.node (BT.node (BT.leaf (342111315826731349273710468480 : ℤ)) (BT.leaf (1891245081015015588405267565440 : ℤ))) (BT.node (BT.leaf (973810722027468967728780988800 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_07_bt_1_items : List (ℕ × BT ℤ 4) := [(2275444963121687752690164480, t_S7_4_bt), (21915500752234598366479246800, t_S7_1_bt), (12019840693515514436722560, t_S7_5_bt), (6868880531746740450310321280, t_S7_39_bt), (8502501811686041672820071040, t_S7_40_bt), (89314495267998006107107080, t_S7_41_bt), (12065974368706281090838465440, t_S7_42_bt), (1970003176017006733699005, t_S7_43_bt), (30349970725666306694075520, t_S7_44_bt), (184504219265700451802960640, t_S7_45_bt), (75343491918690449140706880, t_S7_46_bt), (1739985198256299049638235, t_S7_47_bt), (770863664843808218338560, t_S7_48_bt)]
private lemma c_S7_07_bt_1_eq : sumWeightedInt7 c_S7_07_bt_1_items = c_S7_07_bt_1 := by decide +kernel
lemma c_S7_07_nonneg_1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_07_bt_1.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_07_bt_1_items c_S7_07_bt_1 c_S7_07_bt_1_eq
    (forall_mem_cons_fast7 (t_S7_4_nonneg hA) (forall_mem_cons_fast7 (t_S7_1_nonneg hA) (forall_mem_cons_fast7 (t_S7_5_nonneg hA) (forall_mem_cons_fast7 (t_S7_39_nonneg hA) (forall_mem_cons_fast7 (t_S7_40_nonneg hA) (forall_mem_cons_fast7 (t_S7_41_nonneg hA) (forall_mem_cons_fast7 (t_S7_42_nonneg hA) (forall_mem_cons_fast7 (t_S7_43_nonneg hA) (forall_mem_cons_fast7 (t_S7_44_nonneg hA) (forall_mem_cons_fast7 (t_S7_45_nonneg hA) (forall_mem_cons_fast7 (t_S7_46_nonneg hA) (forall_mem_cons_fast7 (t_S7_47_nonneg hA) (forall_mem_cons_fast7 (t_S7_48_nonneg hA) (forall_mem_nil_fast7 _))))))))))))))

private def chunks_S7_07 : List (BT ℤ 4) :=
  [c_S7_07_bt_0, c_S7_07_bt_1]
private def targetBT_S7_07 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (158945502694592452032201299402880 : ℤ))) (BT.node (BT.leaf (52981834231530817344067099800960 : ℤ)) (BT.leaf (115596729232430874205237308656640 : ℤ)))) (BT.node (BT.node (BT.leaf (19266121538738479034206218109440 : ℤ)) (BT.leaf (202294276156754029859165290149120 : ℤ))) (BT.node (BT.leaf (115596729232430874205237308656640 : ℤ)) (BT.leaf (173395093848646311307855962984960 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (4816530384684619758551554527360 : ℤ)) (BT.leaf (67431425385584676619721763383040 : ℤ))) (BT.node (BT.leaf (96330607693692395171031090547200 : ℤ)) (BT.leaf (105963668463061634688134199601920 : ℤ)))) (BT.node (BT.node (BT.leaf (24082651923423098792757772636800 : ℤ)) (BT.leaf (48165303846846197585515545273600 : ℤ))) (BT.node (BT.leaf (28899182308107718551309327164160 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_07 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨7, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨7, by decide⟩ 21 (by decide) (by decide) 11467929487344332758456082208 (by decide) chunks_S7_07 targetBT_S7_07 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_07, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact c_S7_07_nonneg_0 hA
  · exact c_S7_07_nonneg_1 hA

def c_S7_08_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.zero (0 : ℤ) 2) (BT.node (BT.zero (0 : ℤ) 1) (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (2844323125267847772625920 : ℤ))))) (BT.node (BT.zero (0 : ℤ) 2) (BT.node (BT.zero (0 : ℤ) 1) (BT.node (BT.leaf (2844323125267847772625920 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_08_bt_0_items : List (ℕ × BT ℤ 4) := [(1422161562633923886312960, t_S7_49_bt)]
private lemma c_S7_08_bt_0_eq : sumWeightedInt7 c_S7_08_bt_0_items = c_S7_08_bt_0 := by decide +kernel
lemma c_S7_08_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_08_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_08_bt_0_items c_S7_08_bt_0 c_S7_08_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_49_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_08_bt_1 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (192637744892260929863424000 : ℤ))) (BT.node (BT.leaf (102740130609205829260492800 : ℤ)) (BT.leaf (77055097956904371945369600 : ℤ)))) (BT.node (BT.node (BT.leaf (32106290815376821643904000 : ℤ)) (BT.leaf (308220391827617487781478400 : ℤ))) (BT.node (BT.leaf (231165293870713115836108800 : ℤ)) (BT.leaf (154110195913808743890739200 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (6421258163075364328780800 : ℤ)) (BT.leaf (102740130609205829260492800 : ℤ))) (BT.node (BT.leaf (166952712239959472548300800 : ℤ)) (BT.leaf (89897614283055100602931200 : ℤ)))) (BT.node (BT.node (BT.leaf (38527548978452185972684800 : ℤ)) (BT.leaf (19263774489226092986342400 : ℤ))) (BT.node (BT.leaf (19263774489226092986342400 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_08_bt_1_items : List (ℕ × BT ℤ 4) := [(26755242346147351369920, t_S7_3_bt)]
private lemma c_S7_08_bt_1_eq : sumWeightedInt7 c_S7_08_bt_1_items = c_S7_08_bt_1 := by decide +kernel
lemma c_S7_08_nonneg_1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_08_bt_1.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_08_bt_1_items c_S7_08_bt_1 c_S7_08_bt_1_eq
    (forall_mem_cons_fast7 (t_S7_3_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_08_bt_2 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (10483962339219449872037760 : ℤ))) (BT.node (BT.leaf (6743731533347857560330240 : ℤ)) (BT.leaf (50723390456927852152815360 : ℤ)))) (BT.node (BT.node (BT.leaf (7502834233805248522690560 : ℤ)) (BT.leaf (36687380920259666642023680 : ℤ))) (BT.node (BT.leaf (9986561053094322325831680 : ℤ)) (BT.leaf (70539546284014736654380800 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (2500944744601749507563520 : ℤ)) (BT.leaf (19758094425615405883392000 : ℤ))) (BT.node (BT.leaf (-17217925312675704422400 : ℤ)) (BT.leaf (43523101113613669960030080 : ℤ)))) (BT.node (BT.node (BT.leaf (-3143924642116183233576960 : ℤ)) (BT.leaf (26207890031128534966028160 : ℤ))) (BT.node (BT.leaf (1057510078380437636096640 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_08_bt_2_items : List (ℕ × BT ℤ 4) := [(29030700735739309086720, t_S7_4_bt), (284104261168388650566000, t_S7_1_bt), (144130056742839413760, t_S7_50_bt)]
private lemma c_S7_08_bt_2_eq : sumWeightedInt7 c_S7_08_bt_2_items = c_S7_08_bt_2 := by decide +kernel
lemma c_S7_08_nonneg_2 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_08_bt_2.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_08_bt_2_items c_S7_08_bt_2 c_S7_08_bt_2_eq
    (forall_mem_cons_fast7 (t_S7_4_nonneg hA) (forall_mem_cons_fast7 (t_S7_1_nonneg hA) (forall_mem_cons_fast7 (t_S7_50_nonneg hA) (forall_mem_nil_fast7 _))))

def c_S7_08_bt_3 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.zero (0 : ℤ) 1) (BT.node (BT.leaf (-6081759882047064795517440 : ℤ)) (BT.leaf (-4561319911535298596638080 : ℤ)))) (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (-18245279646141194386552320 : ℤ))) (BT.node (BT.leaf (13683959734605895789914240 : ℤ)) (BT.leaf (9122639823070597193276160 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (1520439970511766198879360 : ℤ)) (BT.leaf (-9122639823070597193276160 : ℤ))) (BT.node (BT.leaf (16724839675629428187672960 : ℤ)) (BT.leaf (6081759882047064795517440 : ℤ)))) (BT.node (BT.node (BT.leaf (-9122639823070597193276160 : ℤ)) (BT.leaf (-4561319911535298596638080 : ℤ))) (BT.node (BT.leaf (4561319911535298596638080 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_08_bt_3_items : List (ℕ × BT ℤ 4) := [(351953696877723657148, t_S7_51_bt)]
private lemma c_S7_08_bt_3_eq : sumWeightedInt7 c_S7_08_bt_3_items = c_S7_08_bt_3 := by decide +kernel
lemma c_S7_08_nonneg_3 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_08_bt_3.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_08_bt_3_items c_S7_08_bt_3 c_S7_08_bt_3_eq
    (forall_mem_cons_fast7 (t_S7_51_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_08_bt_4 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (125805109908488256472199040 : ℤ))) (BT.node (BT.leaf (-3727309187788853477529600 : ℤ)) (BT.leaf (139924285209677983464581760 : ℤ)))) (BT.node (BT.node (BT.leaf (260792179905037252515840 : ℤ)) (BT.leaf (91971637803678667863709440 : ℤ))) (BT.node (BT.leaf (-15616311283890689437192320 : ℤ)) (BT.leaf (122212549915622041260971520 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (521584359810074505031680 : ℤ)) (BT.leaf (26169125090054238016277760 : ℤ))) (BT.node (BT.leaf (35624210769702865773555840 : ℤ)) (BT.leaf (59847110866719701737073280 : ℤ)))) (BT.node (BT.node (BT.leaf (23576412023093478728056320 : ℤ)) (BT.leaf (58764448463898439192043520 : ℤ))) (BT.node (BT.leaf (17126729278313318854796160 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_08_bt_4_items : List (ℕ × BT ℤ 4) := [(1391122837547028841927680, t_S7_52_bt), (813814598279210882085, t_S7_53_bt), (21732681658753104376320, t_S7_54_bt), (27793552188544453352640, t_S7_55_bt), (158310928213626232488960, t_S7_56_bt), (964450586437248921435, t_S7_57_bt), (1814721198012662275800, t_S7_58_bt), (1915244021033013954591360, t_S7_59_bt)]
private lemma c_S7_08_bt_4_eq : sumWeightedInt7 c_S7_08_bt_4_items = c_S7_08_bt_4 := by decide +kernel
lemma c_S7_08_nonneg_4 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_08_bt_4.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_08_bt_4_items c_S7_08_bt_4 c_S7_08_bt_4_eq
    (forall_mem_cons_fast7 (t_S7_52_nonneg hA) (forall_mem_cons_fast7 (t_S7_53_nonneg hA) (forall_mem_cons_fast7 (t_S7_54_nonneg hA) (forall_mem_cons_fast7 (t_S7_55_nonneg hA) (forall_mem_cons_fast7 (t_S7_56_nonneg hA) (forall_mem_cons_fast7 (t_S7_57_nonneg hA) (forall_mem_cons_fast7 (t_S7_58_nonneg hA) (forall_mem_cons_fast7 (t_S7_59_nonneg hA) (forall_mem_nil_fast7 _)))))))))

private def chunks_S7_08 : List (BT ℤ 4) :=
  [c_S7_08_bt_0, c_S7_08_bt_1, c_S7_08_bt_2, c_S7_08_bt_3, c_S7_08_bt_4]
private def targetBT_S7_08 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (6907463159939341360360876800 : ℤ))) (BT.node (BT.leaf (2093170654527073139503296000 : ℤ)) (BT.leaf (5525970527951473088288701440 : ℤ)))) (BT.node (BT.node (BT.leaf (837268261810829255801318400 : ℤ)) (BT.leaf (8791316749013707185913843200 : ℤ))) (BT.node (BT.leaf (5023609570864975534807910400 : ℤ)) (BT.leaf (7535414356297463302211865600 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (230248771997978045345362560 : ℤ)) (BT.leaf (2930438916337902395304614400 : ℤ))) (BT.node (BT.leaf (4604975439959560906907251200 : ℤ)) (BT.leaf (4186341309054146279006592000 : ℤ)))) (BT.node (BT.node (BT.leaf (1046585327263536569751648000 : ℤ)) (BT.leaf (2093170654527073139503296000 : ℤ))) (BT.node (BT.leaf (941926794537182912776483200 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_08 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨8, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨8, by decide⟩ 21 (by decide) (by decide) 498373965363588842738880 (by decide) chunks_S7_08 targetBT_S7_08 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_08, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact c_S7_08_nonneg_0 hA
  · exact c_S7_08_nonneg_1 hA
  · exact c_S7_08_nonneg_2 hA
  · exact c_S7_08_nonneg_3 hA
  · exact c_S7_08_nonneg_4 hA

def c_S7_09_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (195896848307144720059152 : ℤ))) (BT.zero (0 : ℤ) 1)) (BT.node (BT.zero (0 : ℤ) 1) (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (106582559146048972708416 : ℤ))))) (BT.node (BT.zero (0 : ℤ) 2) (BT.node (BT.zero (0 : ℤ) 1) (BT.node (BT.leaf (302479407453193692767568 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_09_bt_0_items : List (ℕ × BT ℤ 4) := [(53291279573024486354208, t_S7_49_bt), (97948424153572360029576, t_S7_60_bt)]
private lemma c_S7_09_bt_0_eq : sumWeightedInt7 c_S7_09_bt_0_items = c_S7_09_bt_0 := by decide +kernel
lemma c_S7_09_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_09_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_09_bt_0_items c_S7_09_bt_0 c_S7_09_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_49_nonneg hA) (forall_mem_cons_fast7 (t_S7_60_nonneg hA) (forall_mem_nil_fast7 _)))

def c_S7_09_bt_1 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (1032450283808720380620000 : ℤ))) (BT.node (BT.leaf (550640151364650869664000 : ℤ)) (BT.leaf (412980113523488152248000 : ℤ)))) (BT.node (BT.node (BT.leaf (172075047301453396770000 : ℤ)) (BT.leaf (1651920454093952608992000 : ℤ))) (BT.node (BT.leaf (1238940340570464456744000 : ℤ)) (BT.leaf (825960227046976304496000 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (34415009460290679354000 : ℤ)) (BT.leaf (550640151364650869664000 : ℤ))) (BT.node (BT.leaf (894790245967557663204000 : ℤ)) (BT.leaf (481810132444069510956000 : ℤ)))) (BT.node (BT.node (BT.leaf (206490056761744076124000 : ℤ)) (BT.leaf (103245028380872038062000 : ℤ))) (BT.node (BT.leaf (103245028380872038062000 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_09_bt_1_items : List (ℕ × BT ℤ 4) := [(143395872751211163975, t_S7_3_bt)]
private lemma c_S7_09_bt_1_eq : sumWeightedInt7 c_S7_09_bt_1_items = c_S7_09_bt_1 := by decide +kernel
lemma c_S7_09_nonneg_1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_09_bt_1.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_09_bt_1_items c_S7_09_bt_1 c_S7_09_bt_1_eq
    (forall_mem_cons_fast7 (t_S7_3_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_09_bt_2 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (599541074518664170015632 : ℤ))) (BT.node (BT.leaf (58655917513525553900928 : ℤ)) (BT.leaf (1092339586057888894206528 : ℤ)))) (BT.node (BT.node (BT.leaf (42970624067314752723504 : ℤ)) (BT.leaf (928627602331265184930048 : ℤ))) (BT.node (BT.leaf (266379359010912589710528 : ℤ)) (BT.leaf (1217913927494656217730624 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (37266880995965370477168 : ℤ)) (BT.leaf (309542534110421728310016 : ℤ))) (BT.node (BT.leaf (323801891788795183925856 : ℤ)) (BT.leaf (736782005312283336173856 : ℤ)))) (BT.node (BT.node (BT.leaf (116078450291408148116256 : ℤ)) (BT.leaf (541891985725432410418512 : ℤ))) (BT.node (BT.leaf (-83155928780913506589312 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_09_bt_2_items : List (ℕ × BT ℤ 4) := [(812678817412110658536, t_S7_4_bt), (3797386836115891836966, t_S7_1_bt), (1000671385824437122, t_S7_61_bt), (22805325866848424760, t_S7_62_bt), (22648094964848387052, t_S7_63_bt), (1547817880850010956352, t_S7_11_bt), (93170989712309023080, t_S7_64_bt), (101499504580279657512, t_S7_65_bt), (52630557265998375662592, t_S7_66_bt), (9989677750403196324, t_S7_67_bt), (660330749520558180, t_S7_68_bt)]
private lemma c_S7_09_bt_2_eq : sumWeightedInt7 c_S7_09_bt_2_items = c_S7_09_bt_2 := by decide +kernel
lemma c_S7_09_nonneg_2 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_09_bt_2.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_09_bt_2_items c_S7_09_bt_2 c_S7_09_bt_2_eq
    (forall_mem_cons_fast7 (t_S7_4_nonneg hA) (forall_mem_cons_fast7 (t_S7_1_nonneg hA) (forall_mem_cons_fast7 (t_S7_61_nonneg hA) (forall_mem_cons_fast7 (t_S7_62_nonneg hA) (forall_mem_cons_fast7 (t_S7_63_nonneg hA) (forall_mem_cons_fast7 (t_S7_11_nonneg hA) (forall_mem_cons_fast7 (t_S7_64_nonneg hA) (forall_mem_cons_fast7 (t_S7_65_nonneg hA) (forall_mem_cons_fast7 (t_S7_66_nonneg hA) (forall_mem_cons_fast7 (t_S7_67_nonneg hA) (forall_mem_cons_fast7 (t_S7_68_nonneg hA) (forall_mem_nil_fast7 _))))))))))))

private def chunks_S7_09 : List (BT ℤ 4) :=
  [c_S7_09_bt_0, c_S7_09_bt_1, c_S7_09_bt_2]
private def targetBT_S7_09 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (63976087232208524474317440 : ℤ))) (BT.node (BT.leaf (21325362410736174824772480 : ℤ)) (BT.leaf (52686189485348196625908480 : ℤ)))) (BT.node (BT.node (BT.leaf (7526598497906885232272640 : ℤ)) (BT.leaf (90319181974882622787271680 : ℤ))) (BT.node (BT.leaf (52686189485348196625908480 : ℤ)) (BT.leaf (75265984979068852322726400 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (2508866165968961744090880 : ℤ)) (BT.leaf (30106393991627540929090560 : ℤ))) (BT.node (BT.leaf (42650724821472349649544960 : ℤ)) (BT.leaf (42650724821472349649544960 : ℤ)))) (BT.node (BT.node (BT.leaf (11289897746860327848408960 : ℤ)) (BT.leaf (22579795493720655696817920 : ℤ))) (BT.node (BT.leaf (11289897746860327848408960 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_09 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨9, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨9, by decide⟩ 35 (by decide) (by decide) 2986745435677335409632 (by decide) chunks_S7_09 targetBT_S7_09 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_09, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact c_S7_09_nonneg_0 hA
  · exact c_S7_09_nonneg_1 hA
  · exact c_S7_09_nonneg_2 hA

end LiebOrder7
