import Conjectures.LiebOrder7.CertsS7_A7T0
import Conjectures.LiebOrder7.CertsS7_S7T0
import Conjectures.LiebOrder7.CertsS7_S7T1
import Conjectures.LiebOrder7.CertsS7_S7T2
import Conjectures.LiebOrder7.CertsS7_S7T3
import Conjectures.LiebOrder7.CertsS7_S7T4

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Equiv Finset LiebOrder5 LiebOrder6

namespace LiebOrder7

def c_A7_split_bt_0 : BT ZHeegner7 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf ZHeegner7.zero) (BT.leaf (⟨15972053047671116303181619200, 0⟩ : ZHeegner7))) (BT.node (BT.leaf (⟨8518428292091262028363530240, 0⟩ : ZHeegner7)) (BT.leaf (⟨6388821219068446521272647680, 0⟩ : ZHeegner7)))) (BT.node (BT.node (BT.leaf (⟨2662008841278519383863603200, 0⟩ : ZHeegner7)) (BT.leaf (⟨25555284876273786085090590720, 0⟩ : ZHeegner7))) (BT.node (BT.leaf (⟨19166463657205339563817943040, 0⟩ : ZHeegner7)) (BT.leaf (⟨6388821219068446521272647680, 0⟩ : ZHeegner7))))) (BT.node (BT.node (BT.node (BT.leaf (⟨532401768255703876772720640, 0⟩ : ZHeegner7)) (BT.leaf (⟨8518428292091262028363530240, 0⟩ : ZHeegner7))) (BT.node (BT.leaf (⟨13842445974648300796090736640, 0⟩ : ZHeegner7)) (BT.leaf (⟨7453624755579854274818088960, 0⟩ : ZHeegner7)))) (BT.node (BT.node (BT.leaf (⟨3194410609534223260636323840, 0⟩ : ZHeegner7)) (BT.leaf (⟨1597205304767111630318161920, 0⟩ : ZHeegner7))) (BT.node (BT.leaf (⟨1597205304767111630318161920, 0⟩ : ZHeegner7)) (BT.leaf (⟨6388821219068446521272647680, 0⟩ : ZHeegner7))))))
private def c_A7_split_bt_0_items : List (ℕ × BT ZHeegner7 4) := [(2218340701065432819886336, t_A7_0_bt)]
private lemma c_A7_split_bt_0_eq : sumWeightedBeta7 c_A7_split_bt_0_items = c_A7_split_bt_0 := by decide +kernel
lemma c_A7_split_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_A7_split_bt_0.dotC ZHeegner7.toC (orbSum7 orbitData_A7 A)).re :=
  sumWeightedBeta7_eq_nonneg orbitData_A7 c_A7_split_bt_0_items c_A7_split_bt_0 c_A7_split_bt_0_eq
    (forall_mem_cons_fast7 (t_A7_0_nonneg hA) (forall_mem_nil_fast7 _))

def c_A7_split_bt_1 : BT ZHeegner7 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf ZHeegner7.zero) (BT.leaf (⟨25566048021535871929841433600, 0⟩ : ZHeegner7))) (BT.node (BT.leaf (⟨5327605397644400715977487360, 0⟩ : ZHeegner7)) (BT.leaf (⟨26841659636297144065145794560, 0⟩ : ZHeegner7)))) (BT.node (BT.node (BT.leaf (⟨1491801265642179439438702080, 0⟩ : ZHeegner7)) (BT.leaf (⟨29828849882668864892273479680, 0⟩ : ZHeegner7))) (BT.node (BT.leaf (⟨14064017198160251022600499200, 0⟩ : ZHeegner7)) (BT.leaf (⟨19720842310147374653770414080, 2373605775383256470458460160⟩ : ZHeegner7))))) (BT.node (BT.node (BT.node (BT.leaf (⟨852201600717862397661381120, 0⟩ : ZHeegner7)) (BT.leaf (⟨8096812135591533264845690880, 0⟩ : ZHeegner7))) (BT.node (BT.leaf (⟨13849621404823024692591298560, 0⟩ : ZHeegner7)) (BT.leaf (⟨20238442623891471213863946240, 0⟩ : ZHeegner7)))) (BT.node (BT.node (BT.leaf (⟨5113209604307174385968286720, 0⟩ : ZHeegner7)) (BT.leaf (⟨10864225015994984839588753920, 0⟩ : ZHeegner7))) (BT.node (BT.leaf (⟨5325811540100719741852346880, 0⟩ : ZHeegner7)) (BT.leaf (⟨17347236534764118183311953920, -2373605775383256470458460160⟩ : ZHeegner7))))))
private def c_A7_split_bt_1_items : List (ℕ × BT ZHeegner7 4) := [(7429526819246500349152512, t_A7_1_bt), (72114754649556274348976, t_A7_2_bt), (1252704485705885938821120, t_A7_3_bt), (365324140183673083164352, t_A7_4_bt), (9423688419781121197965312, t_A7_5_bt), (58366616524389988771584, t_A7_6_bt), (1336062725409275901635328, t_A7_7_bt), (2205906691269648929498592, t_A7_8_bt), (86318620711362013353590784, t_A7_9_bt), (638773900041426740461056, t_A7_10_bt), (26454351466656931887707136, t_A7_11_bt), (78105121982258853625852416, t_A7_12_bt), (4184885576498749924069888, t_A7_13_bt), (882789110611156820179968, t_A7_14_bt)]
private lemma c_A7_split_bt_1_eq : sumWeightedBeta7 c_A7_split_bt_1_items = c_A7_split_bt_1 := by decide +kernel
lemma c_A7_split_nonneg_1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_A7_split_bt_1.dotC ZHeegner7.toC (orbSum7 orbitData_A7 A)).re :=
  sumWeightedBeta7_eq_nonneg orbitData_A7 c_A7_split_bt_1_items c_A7_split_bt_1 c_A7_split_bt_1_eq
    (forall_mem_cons_fast7 (t_A7_1_nonneg hA) (forall_mem_cons_fast7 (t_A7_2_nonneg hA) (forall_mem_cons_fast7 (t_A7_3_nonneg hA) (forall_mem_cons_fast7 (t_A7_4_nonneg hA) (forall_mem_cons_fast7 (t_A7_5_nonneg hA) (forall_mem_cons_fast7 (t_A7_6_nonneg hA) (forall_mem_cons_fast7 (t_A7_7_nonneg hA) (forall_mem_cons_fast7 (t_A7_8_nonneg hA) (forall_mem_cons_fast7 (t_A7_9_nonneg hA) (forall_mem_cons_fast7 (t_A7_10_nonneg hA) (forall_mem_cons_fast7 (t_A7_11_nonneg hA) (forall_mem_cons_fast7 (t_A7_12_nonneg hA) (forall_mem_cons_fast7 (t_A7_13_nonneg hA) (forall_mem_cons_fast7 (t_A7_14_nonneg hA) (forall_mem_nil_fast7 _)))))))))))))))

private def chunks_A7_split : List (BT ZHeegner7 4) :=
  [c_A7_split_bt_0, c_A7_split_bt_1]
private def targetBT_A7_split : BT ZHeegner7 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf ZHeegner7.zero) (BT.leaf (⟨415381010692069882330230528000, 0⟩ : ZHeegner7))) (BT.node (BT.leaf (⟨138460336897356627443410176000, 0⟩ : ZHeegner7)) (BT.leaf (⟨332304808553655905864184422400, 0⟩ : ZHeegner7)))) (BT.node (BT.node (BT.leaf (⟨41538101069206988233023052800, 0⟩ : ZHeegner7)) (BT.leaf (⟨553841347589426509773640704000, 0⟩ : ZHeegner7))) (BT.node (BT.leaf (⟨332304808553655905864184422400, 0⟩ : ZHeegner7)) (BT.leaf (⟨261096635292158211750430617600, 23736057753832564704584601600⟩ : ZHeegner7))))) (BT.node (BT.node (BT.node (BT.leaf (⟨13846033689735662744341017600, 0⟩ : ZHeegner7)) (BT.leaf (⟨166152404276827952932092211200, 0⟩ : ZHeegner7))) (BT.node (BT.leaf (⟨276920673794713254886820352000, 0⟩ : ZHeegner7)) (BT.leaf (⟨276920673794713254886820352000, 0⟩ : ZHeegner7)))) (BT.node (BT.node (BT.leaf (⟨83076202138413976466046105600, 0⟩ : ZHeegner7)) (BT.leaf (⟨124614303207620964699069158400, 0⟩ : ZHeegner7))) (BT.node (BT.leaf (⟨69230168448678313721705088000, 0⟩ : ZHeegner7)) (BT.leaf (⟨237360577538325647045846016000, -23736057753832564704584601600⟩ : ZHeegner7))))))
theorem dominance_A7_split {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonA7 (cte_char_A7 ⟨6, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_A7_split_dominance 65933493760646013068290560 (by decide) chunks_A7_split targetBT_A7_split (by decide +kernel) (by decide +kernel) (fun {B} hB b hb => ?_) hA
  simp only [chunks_A7_split, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact c_A7_split_nonneg_0 hB
  · exact c_A7_split_nonneg_1 hB

def c_S7_01_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (90720 : ℤ))) (BT.node (BT.leaf (20160 : ℤ)) (BT.leaf (84672 : ℤ)))) (BT.node (BT.node (BT.leaf (5040 : ℤ)) (BT.leaf (120960 : ℤ))) (BT.node (BT.leaf (60480 : ℤ)) (BT.leaf (120960 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (1008 : ℤ)) (BT.leaf (40320 : ℤ))) (BT.node (BT.leaf (50400 : ℤ)) (BT.leaf (70560 : ℤ)))) (BT.node (BT.node (BT.leaf (10080 : ℤ)) (BT.leaf (35280 : ℤ))) (BT.node (BT.leaf (15120 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_01_bt_0_items : List (ℕ × BT ℤ 4) := [(7, t_S7_0_bt), (252, t_S7_1_bt), (84, t_S7_2_bt)]
private lemma c_S7_01_bt_0_eq : sumWeightedInt7 c_S7_01_bt_0_items = c_S7_01_bt_0 := by decide +kernel
lemma c_S7_01_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_01_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_01_bt_0_items c_S7_01_bt_0 c_S7_01_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_0_nonneg hA) (forall_mem_cons_fast7 (t_S7_1_nonneg hA) (forall_mem_cons_fast7 (t_S7_2_nonneg hA) (forall_mem_nil_fast7 _))))

private def chunks_S7_01 : List (BT ℤ 4) :=
  [c_S7_01_bt_0]
private def targetBT_S7_01 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (544320 : ℤ))) (BT.node (BT.leaf (120960 : ℤ)) (BT.leaf (508032 : ℤ)))) (BT.node (BT.node (BT.leaf (30240 : ℤ)) (BT.leaf (725760 : ℤ))) (BT.node (BT.leaf (362880 : ℤ)) (BT.leaf (725760 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (6048 : ℤ)) (BT.leaf (241920 : ℤ))) (BT.node (BT.leaf (302400 : ℤ)) (BT.leaf (423360 : ℤ)))) (BT.node (BT.node (BT.leaf (60480 : ℤ)) (BT.leaf (211680 : ℤ))) (BT.node (BT.leaf (90720 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_01 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨1, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨1, by decide⟩ 6 (by decide) (by decide) 144 (by decide) chunks_S7_01 targetBT_S7_01 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_01, List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb; exact c_S7_01_nonneg_0 hA

def c_S7_02_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (7560 : ℤ))) (BT.node (BT.leaf (2520 : ℤ)) (BT.leaf (5616 : ℤ)))) (BT.node (BT.node (BT.leaf (720 : ℤ)) (BT.leaf (10800 : ℤ))) (BT.node (BT.leaf (6480 : ℤ)) (BT.leaf (8640 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (144 : ℤ)) (BT.leaf (3600 : ℤ))) (BT.node (BT.leaf (5040 : ℤ)) (BT.leaf (5040 : ℤ)))) (BT.node (BT.node (BT.leaf (1080 : ℤ)) (BT.leaf (2160 : ℤ))) (BT.node (BT.leaf (1080 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_02_bt_0_items : List (ℕ × BT ℤ 4) := [(1, t_S7_0_bt), (6, t_S7_1_bt), (7, t_S7_2_bt)]
private lemma c_S7_02_bt_0_eq : sumWeightedInt7 c_S7_02_bt_0_items = c_S7_02_bt_0 := by decide +kernel
lemma c_S7_02_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_02_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_02_bt_0_items c_S7_02_bt_0 c_S7_02_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_0_nonneg hA) (forall_mem_cons_fast7 (t_S7_1_nonneg hA) (forall_mem_cons_fast7 (t_S7_2_nonneg hA) (forall_mem_nil_fast7 _))))

private def chunks_S7_02 : List (BT ℤ 4) :=
  [c_S7_02_bt_0]
private def targetBT_S7_02 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (105840 : ℤ))) (BT.node (BT.leaf (35280 : ℤ)) (BT.leaf (78624 : ℤ)))) (BT.node (BT.node (BT.leaf (10080 : ℤ)) (BT.leaf (151200 : ℤ))) (BT.node (BT.leaf (90720 : ℤ)) (BT.leaf (120960 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (2016 : ℤ)) (BT.leaf (50400 : ℤ))) (BT.node (BT.leaf (70560 : ℤ)) (BT.leaf (70560 : ℤ)))) (BT.node (BT.node (BT.leaf (15120 : ℤ)) (BT.leaf (30240 : ℤ))) (BT.node (BT.leaf (15120 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_02 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨2, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨2, by decide⟩ 14 (by decide) (by decide) 12 (by decide) chunks_S7_02 targetBT_S7_02 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_02, List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb; exact c_S7_02_nonneg_0 hA

def c_S7_03_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (376696323461379886351103877904800 : ℤ))) (BT.node (BT.leaf (200904705846069272720588734882560 : ℤ)) (BT.leaf (150678529384551954540441551161920 : ℤ)))) (BT.node (BT.node (BT.leaf (62782720576896647725183979650800 : ℤ)) (BT.leaf (602714117538207818161766204647680 : ℤ))) (BT.node (BT.leaf (452035588153655863621324653485760 : ℤ)) (BT.leaf (301357058769103909080883102323840 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (12556544115379329545036795930160 : ℤ)) (BT.leaf (200904705846069272720588734882560 : ℤ))) (BT.node (BT.leaf (326470146999862568170956694184160 : ℤ)) (BT.leaf (175791617615310613630515143022240 : ℤ)))) (BT.node (BT.node (BT.leaf (75339264692275977270220775580960 : ℤ)) (BT.leaf (37669632346137988635110387790480 : ℤ))) (BT.node (BT.leaf (37669632346137988635110387790480 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_03_bt_0_items : List (ℕ × BT ℤ 4) := [(52318933814080539770986649709, t_S7_3_bt)]
private lemma c_S7_03_bt_0_eq : sumWeightedInt7 c_S7_03_bt_0_items = c_S7_03_bt_0 := by decide +kernel
lemma c_S7_03_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_03_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_03_bt_0_items c_S7_03_bt_0 c_S7_03_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_3_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_03_bt_1 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (334909659928547501989604682040800 : ℤ))) (BT.node (BT.leaf (6647039309326215545451261768240 : ℤ)) (BT.leaf (383025958157893586715089868797280 : ℤ)))) (BT.node (BT.node (BT.leaf (-3482221961069365363458266322000 : ℤ)) (BT.leaf (286793361699201417264119495284320 : ℤ))) (BT.node (BT.leaf (81668899388789677634206766473440 : ℤ)) (BT.leaf (410248924620823479259825457621760 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (2268580538577491045394632402040 : ℤ)) (BT.leaf (95597787233067139088039831761440 : ℤ))) (BT.node (BT.leaf (147933841926755690722849012446240 : ℤ)) (BT.leaf (239311872695480362901564850279360 : ℤ)))) (BT.node (BT.node (BT.leaf (43261732539378587453230651076640 : ℤ)) (BT.leaf (199532362117171140811792465524720 : ℤ))) (BT.node (BT.leaf (95756489539473396678772467199320 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_03_bt_1_items : List (ℕ × BT ℤ 4) := [(306906415371612102726476062560, t_S7_4_bt), (1396933242549549311053774286260, t_S7_1_bt), (1015274524875202780040200950, t_S7_5_bt), (5297990983440577003022550480, t_S7_6_bt), (895567596093541963764612176310, t_S7_7_bt), (173364965817615011646038233800, t_S7_8_bt), (97116112319118189356817697905, t_S7_9_bt), (12801390826320380170315886940, t_S7_10_bt), (347188333733005854719829166730, t_S7_11_bt), (2516079877636330909572372270, t_S7_12_bt), (1020559544969448338616947535, t_S7_13_bt), (788689830787217607497059440, t_S7_14_bt), (404724065027407290085254600, t_S7_15_bt)]
private lemma c_S7_03_bt_1_eq : sumWeightedInt7 c_S7_03_bt_1_items = c_S7_03_bt_1 := by decide +kernel
lemma c_S7_03_nonneg_1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_03_bt_1.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_03_bt_1_items c_S7_03_bt_1 c_S7_03_bt_1_eq
    (forall_mem_cons_fast7 (t_S7_4_nonneg hA) (forall_mem_cons_fast7 (t_S7_1_nonneg hA) (forall_mem_cons_fast7 (t_S7_5_nonneg hA) (forall_mem_cons_fast7 (t_S7_6_nonneg hA) (forall_mem_cons_fast7 (t_S7_7_nonneg hA) (forall_mem_cons_fast7 (t_S7_8_nonneg hA) (forall_mem_cons_fast7 (t_S7_9_nonneg hA) (forall_mem_cons_fast7 (t_S7_10_nonneg hA) (forall_mem_cons_fast7 (t_S7_11_nonneg hA) (forall_mem_cons_fast7 (t_S7_12_nonneg hA) (forall_mem_cons_fast7 (t_S7_13_nonneg hA) (forall_mem_cons_fast7 (t_S7_14_nonneg hA) (forall_mem_cons_fast7 (t_S7_15_nonneg hA) (forall_mem_nil_fast7 _))))))))))))))

private def chunks_S7_03 : List (BT ℤ 4) :=
  [c_S7_03_bt_0, c_S7_03_bt_1]
private def targetBT_S7_03 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (10674089750848910825110628399184000 : ℤ))) (BT.node (BT.leaf (3113276177330932323990599949762000 : ℤ)) (BT.leaf (8005567313136683118832971299388000 : ℤ)))) (BT.node (BT.node (BT.leaf (889507479237409235425885699932000 : ℤ)) (BT.leaf (13342612188561138531388285498980000 : ℤ))) (BT.node (BT.leaf (8005567313136683118832971299388000 : ℤ)) (BT.leaf (10674089750848910825110628399184000 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (222376869809352308856471424983000 : ℤ)) (BT.leaf (4447537396187046177129428499660000 : ℤ))) (BT.node (BT.leaf (7116059833899273883407085599456000 : ℤ)) (BT.leaf (6226552354661864647981199899524000 : ℤ)))) (BT.node (BT.node (BT.leaf (1779014958474818470851771399864000 : ℤ)) (BT.leaf (3558029916949636941703542799728000 : ℤ))) (BT.node (BT.leaf (2001391828284170779708242824847000 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_03 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨3, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨3, by decide⟩ 15 (by decide) (by decide) 1058937475282630042173673452300 (by decide) chunks_S7_03 targetBT_S7_03 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_03, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact c_S7_03_nonneg_0 hA
  · exact c_S7_03_nonneg_1 hA

def c_S7_04_bt_0 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (7200 : ℤ))) (BT.node (BT.leaf (3840 : ℤ)) (BT.leaf (2880 : ℤ)))) (BT.node (BT.node (BT.leaf (1200 : ℤ)) (BT.leaf (11520 : ℤ))) (BT.node (BT.leaf (8640 : ℤ)) (BT.leaf (5760 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (240 : ℤ)) (BT.leaf (3840 : ℤ))) (BT.node (BT.leaf (6240 : ℤ)) (BT.leaf (3360 : ℤ)))) (BT.node (BT.node (BT.leaf (1440 : ℤ)) (BT.leaf (720 : ℤ))) (BT.node (BT.leaf (720 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_04_bt_0_items : List (ℕ × BT ℤ 4) := [(1, t_S7_3_bt)]
private lemma c_S7_04_bt_0_eq : sumWeightedInt7 c_S7_04_bt_0_items = c_S7_04_bt_0 := by decide +kernel
lemma c_S7_04_nonneg_0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_04_bt_0.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_04_bt_0_items c_S7_04_bt_0 c_S7_04_bt_0_eq
    (forall_mem_cons_fast7 (t_S7_3_nonneg hA) (forall_mem_nil_fast7 _))

def c_S7_04_bt_1 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (2880 : ℤ))) (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (5760 : ℤ)))) (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (1920 : ℤ))) (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (5760 : ℤ))))) (BT.node (BT.node (BT.zero (0 : ℤ) 1) (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (2880 : ℤ)))) (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (2880 : ℤ))) (BT.node (BT.leaf (960 : ℤ)) (BT.leaf (0 : ℤ))))))
private def c_S7_04_bt_1_items : List (ℕ × BT ℤ 4) := [(40, t_S7_1_bt)]
private lemma c_S7_04_bt_1_eq : sumWeightedInt7 c_S7_04_bt_1_items = c_S7_04_bt_1 := by decide +kernel
lemma c_S7_04_nonneg_1 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    0 ≤ (c_S7_04_bt_1.dotC (Int.cast : ℤ → ℂ) (orbSum7 orbitData_S7 A)).re :=
  sumWeightedInt7_eq_nonneg orbitData_S7 c_S7_04_bt_1_items c_S7_04_bt_1 c_S7_04_bt_1_eq
    (forall_mem_cons_fast7 (t_S7_1_nonneg hA) (forall_mem_nil_fast7 _))

private def chunks_S7_04 : List (BT ℤ 4) :=
  [c_S7_04_bt_0, c_S7_04_bt_1]
private def targetBT_S7_04 : BT ℤ 4 :=
  (BT.node (BT.node (BT.node (BT.node (BT.leaf (0 : ℤ)) (BT.leaf (141120 : ℤ))) (BT.node (BT.leaf (53760 : ℤ)) (BT.leaf (120960 : ℤ)))) (BT.node (BT.node (BT.leaf (16800 : ℤ)) (BT.leaf (188160 : ℤ))) (BT.node (BT.leaf (120960 : ℤ)) (BT.leaf (161280 : ℤ))))) (BT.node (BT.node (BT.node (BT.leaf (3360 : ℤ)) (BT.leaf (53760 : ℤ))) (BT.node (BT.leaf (87360 : ℤ)) (BT.leaf (87360 : ℤ)))) (BT.node (BT.node (BT.leaf (20160 : ℤ)) (BT.leaf (50400 : ℤ))) (BT.node (BT.leaf (23520 : ℤ)) (BT.leaf (0 : ℤ))))))
theorem dominance_S7_04 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.PosSemidef) :
    (d_chi_H canonS7 (cte_char_S7 ⟨4, by decide⟩) A).re ≤ A.permanent.re := by
  refine cert_S7_int_dominance ⟨4, by decide⟩ 14 (by decide) (by decide) 16 (by decide) chunks_S7_04 targetBT_S7_04 (by decide +kernel) (by decide +kernel) fun b hb => ?_
  simp only [chunks_S7_04, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact c_S7_04_nonneg_0 hA
  · exact c_S7_04_nonneg_1 hA

end LiebOrder7
