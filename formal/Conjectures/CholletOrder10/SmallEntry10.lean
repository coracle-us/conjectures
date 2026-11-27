import Conjectures.CholletOrder10.BernsteinReal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Prerequisites and Small-Entry Certificates (`n = 1..10`)

This module proves over `ℝ` and `ℕ` (zero `sorry`, zero `native_decide`):
1. `single_border_n1_to_6`: exact inequalities `m + 1 ≤ 2^m ≤ (m + 1)^2` for `0 ≤ m ≤ 5`.
2. `r1_edge_case_n7_to_10`: exact rational inequalities at `t = 5/3`, `M = 54/25` for `0 ≤ m ≤ 8`.
3. `lieb_matching_n8`, `lieb_matching_n9`: `C_aa 8 (7/20) < 2/7` and `C_aa 9 (8/25) < 2/9`.
4. `small_entry_n10_master`: all four piecewise Bernstein polynomials for `n = 10` on
   `[0, 1539/1250]`, proving
   `1 + ∑ m ∈ Finset.Icc 2 10, min (b1_10 m * u^2) (P_10 m * u^m) ≤ max (R1_10 u) (R2_10 u)`
   for every real `u ∈ Set.Icc 0 uMax10`.
-/

namespace CholletOrder10.SmallEntry10

open Polynomial CholletOrder10

/-! ### Part 1: Single-border (`n = 1..6`) and unified `r = 1` edge case (`n = 7..10`) -/

theorem single_border_n1_to_6 (m : ℕ) (hm : m ≤ 5) :
    m + 1 ≤ 2 ^ m ∧ 2 ^ m ≤ (m + 1) ^ 2 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
      m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  all_goals norm_num

theorem r1_edge_case_n7_to_10 (m : ℕ) (hm : m ≤ 8) :
    (((m + 2) * (m + 1) : ℕ) : ℝ) ≤ (54 / 25 : ℝ) * (5 / 3 : ℝ) ^ (2 * m) ∧
    (54 / 25 : ℝ) * (5 / 3 : ℝ) ^ (2 * m) ≤ ((((m + 2) * (m + 1) : ℕ) : ℝ)) ^ 2 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  all_goals norm_num

/-! ### Part 2: Derangements and `2 × 2` matching-averaged Lieb bounds (`n = 8, 9`) -/

/-- Exact number of derangements `d_m` of `m` elements. -/
def derangements : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => (k + 1) * (derangements (k + 1) + derangements k)

/-- Edge-counting upper-bound coefficient `C_aa(n, ε)` for `per(A ∘ Ā) ≤ 1 + C_aa(n, ε) s`. -/
noncomputable def C_aa (n : ℕ) (eps : ℝ) : ℝ :=
  (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) *
    ∑ m ∈ Finset.Icc 2 n, ((Nat.choose n m * derangements m : ℕ) : ℝ) * (eps ^ 2) ^ (m - 1)

private lemma sum_icc_2_8 (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 2 8, f m = f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [show Finset.Icc 2 8 = {2, 3, 4, 5, 6, 7, 8} by decide]
  simp [add_assoc]

private lemma sum_icc_2_9 (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 2 9, f m = f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [show Finset.Icc 2 9 = {2, 3, 4, 5, 6, 7, 8, 9} by decide]
  simp [add_assoc]

private lemma sum_icc_2_10 (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 2 10, f m =
      f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  rw [show Finset.Icc 2 10 = {2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  simp [add_assoc]

theorem lieb_matching_n8 : C_aa 8 (7 / 20 : ℝ) < 2 / 7 := by
  rw [C_aa, sum_icc_2_8]
  norm_num [derangements, Nat.choose]

theorem lieb_matching_n9 : C_aa 9 (8 / 25 : ℝ) < 2 / 9 := by
  rw [C_aa, sum_icc_2_9]
  norm_num [derangements, Nat.choose]

/-! ### Part 3: Order `n = 10` small-entry constants and real Bernstein certification -/

noncomputable def eps10 : ℝ := 9 / 25
noncomputable def E10 : ℝ := eps10 ^ 2
noncomputable def c3_10 : ℝ := 1 - (2 / 3 : ℝ) * eps10
noncomputable def M10 : ℝ := 3 * c3_10 * E10
noncomputable def L6_10 : ℝ :=
  1 - M10 / 2 + M10 ^ 2 / 3 - M10 ^ 3 / 4 + M10 ^ 4 / 5 - M10 ^ 5 / 6
noncomputable def uMax10 : ℝ := (19 / 2 : ℝ) * E10
noncomputable def a1_10 : ℝ := c3_10 / (10 * E10)
noncomputable def a2_10 : ℝ := c3_10 * L6_10 / (5 * E10)

noncomputable def b1_10 (m : ℕ) : ℝ :=
  ((Nat.choose 10 m * derangements m : ℕ) : ℝ) / 90 * E10 ^ (m - 2)

noncomputable def rho_10 : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 17 / 20
  | L =>
    if L % 2 = 0 then (9 / 10 : ℝ) ^ (L / 2 - 1)
    else (9 / 10 : ℝ) ^ ((L - 1) / 2 - 1) * (19 / 20 : ℝ)

noncomputable def P_10 : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | m + 2 =>
    (∑ j ∈ Finset.range (m + 1), rho_10 (j + 2) * P_10 (m - j)) / ((m + 2 : ℕ) : ℝ)
termination_by n => n

theorem P_10_rec (m : ℕ) :
    P_10 (m + 2) =
      (∑ L ∈ Finset.Icc 2 (m + 2), rho_10 L * P_10 (m + 2 - L)) / ((m + 2 : ℕ) : ℝ) := by
  rw [P_10]
  congr 1
  refine Finset.sum_bij (fun j _ => j + 2) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]; omega
  · intro j1 _ j2 _ h; omega
  · intro L hL
    rw [Finset.mem_Icc] at hL
    refine ⟨L - 2, ?_, by omega⟩
    rw [Finset.mem_range]; omega
  · intro j _; congr 2; omega

noncomputable def R1_10 (u : ℝ) : ℝ := (1 + a1_10 * u ^ 2) ^ 2
noncomputable def R2_10 (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 7, (a2_10 * u ^ 2) ^ j / (Nat.factorial j : ℝ)

theorem uMax10_eq : uMax10 = (1539 : ℝ) / (1250 : ℝ) := by
  norm_num [uMax10, E10, eps10]

theorem uMax10_sq_gt : 90 * E10 ^ 2 < uMax10 ^ 2 := by
  norm_num [uMax10, E10, eps10]

theorem M10_mem_Ioo : 0 < M10 ∧ M10 < 1 := by
  norm_num [M10, c3_10, E10, eps10]

theorem L6_10_pos : 0 < L6_10 := by
  norm_num [L6_10, M10, c3_10, E10, eps10]

theorem rho3_sq_gt : (64 / 90 : ℝ) < (rho_10 3) ^ 2 := by
  norm_num [rho_10]

theorem odd_sq_gt : (9 / 10 : ℝ) < (19 / 20 : ℝ) ^ 2 := by
  norm_num

private lemma a1_10_val : a1_10 = 95 / 162 := by
  norm_num [a1_10, c3_10, E10, eps10]

private lemma a2_10_val : a2_10 = 62007954458143686527353 / 60349702835083007812500 := by
  norm_num [a2_10, c3_10, L6_10, M10, E10, eps10]

private lemma b1_10_2 : b1_10 2 = 1 / 2 := by norm_num [b1_10, derangements, Nat.choose, E10, eps10]
private lemma b1_10_3 : b1_10 3 = 216 / 625 := by norm_num [b1_10, derangements, Nat.choose, E10, eps10]
private lemma b1_10_4 : b1_10 4 = 137781 / 390625 := by norm_num [b1_10, derangements, Nat.choose, E10, eps10]
private lemma b1_10_5 : b1_10 5 = 327367656 / 1220703125 := by norm_num [b1_10, derangements, Nat.choose, E10, eps10]
private lemma b1_10_6 : b1_10 6 = 5323444497 / 30517578125 := by norm_num [b1_10, derangements, Nat.choose, E10, eps10]
private lemma b1_10_7 : b1_10 7 = 8619331039272 / 95367431640625 := by norm_num [b1_10, derangements, Nat.choose, E10, eps10]
private lemma b1_10_8 : b1_10 8 = 4189277314622673 / 119209289550781250 := by norm_num [b1_10, derangements, Nat.choose, E10, eps10]
private lemma b1_10_9 : b1_10 9 = 339328920618608184 / 37252902984619140625 := by norm_num [b1_10, derangements, Nat.choose, E10, eps10]
private lemma b1_10_10 : b1_10 10 = 274856631592204723689 / 232830643653869628906250 := by norm_num [b1_10, derangements, Nat.choose, E10, eps10]

private lemma P_10_2 : P_10 2 = 1 / 2 := by
  rw [P_10]; simp [P_10, rho_10]
private lemma P_10_3 : P_10 3 = 17 / 60 := by
  rw [P_10]; simp [Finset.sum_range_succ, P_10, rho_10]; norm_num
private lemma P_10_4 : P_10 4 = 7 / 20 := by
  rw [P_10]; simp [Finset.sum_range_succ, P_10_2, P_10, rho_10]; norm_num
private lemma P_10_5 : P_10 5 = 469 / 1500 := by
  rw [P_10]; simp [Finset.sum_range_succ, P_10_2, P_10_3, P_10, rho_10]; norm_num
private lemma P_10_6 : P_10 6 = 2221 / 7200 := by
  rw [P_10]; simp [Finset.sum_range_succ, P_10_2, P_10_3, P_10_4, P_10, rho_10]; norm_num
private lemma P_10_7 : P_10 7 = 12373 / 42000 := by
  rw [P_10]; simp [Finset.sum_range_succ, P_10_2, P_10_3, P_10_4, P_10_5, P_10, rho_10]; norm_num
private lemma P_10_8 : P_10 8 = 101947 / 360000 := by
  rw [P_10]; simp [Finset.sum_range_succ, P_10_2, P_10_3, P_10_4, P_10_5, P_10_6, P_10, rho_10]; norm_num
private lemma P_10_9 : P_10 9 = 12319003 / 45360000 := by
  rw [P_10]; simp [Finset.sum_range_succ, P_10_2, P_10_3, P_10_4, P_10_5, P_10_6, P_10_7, P_10, rho_10]; norm_num
private lemma P_10_10 : P_10 10 = 8192117 / 31500000 := by
  rw [P_10]; simp [Finset.sum_range_succ, P_10_2, P_10_3, P_10_4, P_10_5, P_10_6, P_10_7, P_10_8, P_10, rho_10]; norm_num

/-! #### Four exact Bernstein polynomial certificates covering `[0, 1539/1250]` -/

private def piece1_s : ScaledIPoly :=
  ⟨[61803000000, -26025300000, -561400000, -28719684000, -28334407500, -27059751000, -26011777050, -24945981075, -23888213172],
   1, 91854000000⟩

private def piece2_s : ScaledIPoly :=
  ⟨[107344119424993483149450364752, -48475898802280426025390625000, -1045688986778259277343750000, -53494580090045928955078125000, -52776946686208248138427734375, -50402713939547538757324218750],
   1, 171091407537460327148437500000⟩

private def piece3_s : ScaledIPoly :=
  ⟨[7556090450413222070680689946387440020956975797585460293198534878085540070562696154162635187034879891143646091222763061523437500000000000000,
    -9855552667622341405405936271645641160127590523813923315716979543006567662947086164420412712772190388932358473539352416992187500000000000000,
    6186558186180589395327073110886367742459089509285755484779488508953163478081019832600321445292834710016904864460229873657226562500000000000,
    -10875892237917360280318550850357189891999623425102894200167678601576659373934549202619231911270958335080649703741073608398437500000000000000,
    6288526112737198042715645150055696518240986163624205164205824340647117145324824561387704567605450023393132141791284084320068359375000000000,
    0,
    1615329581129159451206442879467138208976765389472900101883099137716659187056654086468661714796740680455400251958053559064865112304687500000,
    0,
    331942920664462513871386879147885662451669975394382937444598769806194797879876681345546921518124000208486501411250679194927215576171875000,
    0,
    56843973652232713658384117083462741765258016414102246944375902457603536337356299509836947448845209920443169911255762685035318042200464529],
   1, 34784303532784734372020951546984615859273848907578552879001104269434944692754421756777927221548907255055382847785949707031250000000000000000⟩

private def piece4_s : ScaledIPoly :=
  ⟨[-26062902174674867715683749270258466714454402450425480405132104543537799297302580252017750739312873520248103886842727661132812500000000000000,
    0,
    18361064422655246425534406152330983293204936626938248992429875003255394120545067447472595972834952249286288861185312271118164062500000000000,
    0,
    6288526112737198042715645150055696518240986163624205164205824340647117145324824561387704567605450023393132141791284084320068359375000000000,
    0,
    1615329581129159451206442879467138208976765389472900101883099137716659187056654086468661714796740680455400251958053559064865112304687500000,
    0,
    331942920664462513871386879147885662451669975394382937444598769806194797879876681345546921518124000208486501411250679194927215576171875000,
    0,
    56843973652232713658384117083462741765258016414102246944375902457603536337356299509836947448845209920443169911255762685035318042200464529],
   1, 34784303532784734372020951546984615859273848907578552879001104269434944692754421756777927221548907255055382847785949707031250000000000000000⟩

theorem piece1_pos : ∀ u ∈ Set.Icc (0 : ℝ) ((3 : ℝ) / (5 : ℝ)),
    0 < piece1_s.toRealPoly.eval u := by
  intro u hu
  exact ScaledIPoly.pos_of_checkPosOnIcc 0 1 3 5 piece1_s
    [(0, 3, 5, 9, [2682421875000000, 20781632812500000, 70354845312500000, 135661160775000000, 162411360332812500, 122897889734125000, 56768237981973750, 14269152038316375, 1375555350252737])]
    rfl rfl rfl u (by simpa using hu)

theorem piece2_pos : ∀ u ∈ Set.Icc ((3 : ℝ) / (5 : ℝ)) ((4 : ℝ) / (5 : ℝ)),
    0 < piece2_s.toRealPoly.eval u := by
  intro u hu
  exact ScaledIPoly.pos_of_checkPosOnIcc 3 5 4 5 piece2_s
    [(3, 4, 5, 3125, [55568095482463327967565599127, 240687454881641705450620964385, 394260704697913804883175522520, 291445467449969926709347397520, 84691786778840859350767448760, 2371535759145704829137864752])]
    rfl rfl rfl u (by simpa using hu)

theorem piece3_pos : ∀ u ∈ Set.Icc ((4 : ℝ) / (5 : ℝ)) (1 : ℝ),
    0 < piece3_s.toRealPoly.eval u := by
  intro u hu
  exact ScaledIPoly.pos_of_checkPosOnIcc 4 5 1 1 piece3_s
    [(4, 5, 5, 1, [10972776749431421192093696745121586106746885442573771150806657348028236995877549292357822530105057697935501282664984917196353476463918394293960704, 101620733301197551326547752196194066380710194956289430423066678710973669896416421870559125945883581155720172141268104342418712889392729928674508800, 427461087910315474971709597610076020389712246624305156912463242643058822806307450453954837744733080300907244592392413804929494011623168348794112000, 1080677863653965583522500986112977448771206948506909331454067200188091841830124964811233375831661964140895612208117527372194128394863686162647040000, 1828231227007436922874266213104880519127495350157244141463382611447965574009680550344293190611912265581448025453881340128058437296869782230790400000, 2173969133697959039531713931083409978346319922706836828509044971719309923410390201315372078651273412269045688872005269608340030594352524908685600000, 1847763399388969738353278238627631196321991286221019189039672969034614535393620453626395945787192911415846731507372761236960446755591822821547500000, 1110674810561128603047985276417893095338672129477940244912288327860296888320358118019727004614846314823527866122950339220058709326602016998650000000, 451563136806979826322703893392933251610513464770084327082270213790501182499978617692772902986163139798124511316899839117641928579293654818703125000, 111781960803339047689078157365545194225184277275234811207230012914196797454250990856650469009472650885182590312981723624102666501061498693671875000, 12732874211300415056007177353761326589096981473242077271203744073076671663679611801123653902868415928955125424554794873583350271465428120400390625])]
    rfl rfl rfl u (by simpa using hu)

theorem piece4_pos : ∀ u ∈ Set.Icc (1 : ℝ) ((1539 : ℝ) / (1250 : ℝ)),
    0 < piece4_s.toRealPoly.eval u := by
  intro u hu
  exact ScaledIPoly.pos_of_checkPosOnIcc 1 1 1539 1250 piece4_s
    [(1250, 1539, 1250, 1, [5502298811110029288591033851976503712918737171388781049993528149511380957823235766651065879419805882644346350938348986676405815389564628982916474342346191406250000000000, 216066870724938650619648172805477503877354955145299097011601261330242361633144350785589083565217251702303359654231363391021582076911962305019125342369079589843750000000000, 1742885086643903998779265197582297820354572432286879803647733101162258945937399509131940589922174529280743630871873218298573842825182405250749721556901931762695312500000000, 6834487373699618538357206614539849075148577404801863028571698109971879091237237323318092392479508104780716667156912794996285328640736360136076838255500793457031250000000000, 16036511663262388744184565100517458031507127508282363802950054826721954606984901591691117299430359818124860165601219370685617172501564288252752998146860847473144531250000000, 24458815695655690649133348651926288108653853116642551046179076801545200181619308183052612380075364342778728054703232081407304493314547887841021616033018195471191406250000000, 25020481002690799041414520472419916945646530291654351704913212836961177920792355388723299900416244970290239701317466427484935240206516135668485320448234059910864257812500000, 17129168925039374192604750009283581555458391940929197598051349761736952351095662099116462804615963040531783067686811521150446185805543895472251078080911358657505703125000000, 7559359307584664935053909628013652905688728845138162928777413460132017070368619073770468878516821606265938754226434312251121614572497370648737742367609667358576633132812500, 1950217590943357362215816625223230735209960474016222660061084535670559885527353009932851006323869172466270376249972327053362803804781720537788972307968314513842699637637500, 224017097301139707205969953665441141277824434497617890522659156680080996978947216346680243279699409658934310782236489391220509370741795557270530426102412772409645210635929])]
    rfl rfl rfl u (by simpa using hu)

private lemma piece1_eval_eq (u : ℝ) :
    u ^ 2 * piece1_s.toRealPoly.eval u =
      R1_10 u - (1 + b1_10 2 * u ^ 2 + P_10 3 * u ^ 3 + P_10 4 * u ^ 4 + P_10 5 * u ^ 5 +
        P_10 6 * u ^ 6 + P_10 7 * u ^ 7 + P_10 8 * u ^ 8 + P_10 9 * u ^ 9 + P_10 10 * u ^ 10) := by
  simp only [piece1_s, ScaledIPoly.toRealPoly, IPoly.toPoly, R1_10, a1_10_val, b1_10_2,
    P_10_3, P_10_4, P_10_5, P_10_6, P_10_7, P_10_8, P_10_9, P_10_10,
    eval_mul, eval_add, eval_C, eval_X, eval_zero]
  ring

private lemma piece2_eval_eq (u : ℝ) :
    u ^ 2 * piece2_s.toRealPoly.eval u =
      R1_10 u - (1 + b1_10 2 * u ^ 2 + P_10 3 * u ^ 3 + P_10 4 * u ^ 4 + P_10 5 * u ^ 5 +
        P_10 6 * u ^ 6 + P_10 7 * u ^ 7 + b1_10 8 * u ^ 2 + b1_10 9 * u ^ 2 + b1_10 10 * u ^ 2) := by
  simp only [piece2_s, ScaledIPoly.toRealPoly, IPoly.toPoly, R1_10, a1_10_val, b1_10_2,
    P_10_3, P_10_4, P_10_5, P_10_6, P_10_7, b1_10_8, b1_10_9, b1_10_10,
    eval_mul, eval_add, eval_C, eval_X, eval_zero]
  ring

private lemma R2_10_expand (u : ℝ) :
    R2_10 u = 1 + a2_10 * u ^ 2 + (a2_10 * u ^ 2) ^ 2 / 2 + (a2_10 * u ^ 2) ^ 3 / 6 +
      (a2_10 * u ^ 2) ^ 4 / 24 + (a2_10 * u ^ 2) ^ 5 / 120 + (a2_10 * u ^ 2) ^ 6 / 720 := by
  simp only [R2_10, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

private lemma piece3_eval_eq (u : ℝ) :
    u ^ 2 * piece3_s.toRealPoly.eval u =
      R2_10 u - (1 + b1_10 2 * u ^ 2 + P_10 3 * u ^ 3 + P_10 4 * u ^ 4 + P_10 5 * u ^ 5 +
        b1_10 6 * u ^ 2 + b1_10 7 * u ^ 2 + b1_10 8 * u ^ 2 + b1_10 9 * u ^ 2 + b1_10 10 * u ^ 2) := by
  rw [R2_10_expand]
  simp only [piece3_s, ScaledIPoly.toRealPoly, IPoly.toPoly, a2_10_val, b1_10_2,
    P_10_3, P_10_4, P_10_5, b1_10_6, b1_10_7, b1_10_8, b1_10_9, b1_10_10,
    eval_mul, eval_add, eval_C, eval_X, eval_zero]
  ring

private lemma piece4_eval_eq (u : ℝ) :
    u ^ 2 * piece4_s.toRealPoly.eval u =
      R2_10 u - (1 + b1_10 2 * u ^ 2 + b1_10 3 * u ^ 2 + b1_10 4 * u ^ 2 + b1_10 5 * u ^ 2 +
        b1_10 6 * u ^ 2 + b1_10 7 * u ^ 2 + b1_10 8 * u ^ 2 + b1_10 9 * u ^ 2 + b1_10 10 * u ^ 2) := by
  rw [R2_10_expand]
  simp only [piece4_s, ScaledIPoly.toRealPoly, IPoly.toPoly, a2_10_val, b1_10_2,
    b1_10_3, b1_10_4, b1_10_5, b1_10_6, b1_10_7, b1_10_8, b1_10_9, b1_10_10,
    eval_mul, eval_add, eval_C, eval_X, eval_zero]
  ring

/-- Master small-entry inequality for order `n = 10` over all real `u ∈ [0, uMax10]`. -/
theorem small_entry_n10_master (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) uMax10) :
    1 + ∑ m ∈ Finset.Icc 2 10, min (b1_10 m * u ^ 2) (P_10 m * u ^ m) ≤
      max (R1_10 u) (R2_10 u) := by
  rw [sum_icc_2_10]
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hmin2 : min (b1_10 2 * u ^ 2) (P_10 2 * u ^ 2) ≤ b1_10 2 * u ^ 2 := min_le_left _ _
  by_cases h1 : u ≤ 3 / 5
  · have hpos := piece1_pos u ⟨hu.1, h1⟩
    have hmul : 0 ≤ u ^ 2 * piece1_s.toRealPoly.eval u := mul_nonneg hu2 (le_of_lt hpos)
    rw [piece1_eval_eq] at hmul
    have hle : 1 + (min (b1_10 2 * u ^ 2) (P_10 2 * u ^ 2) +
        min (b1_10 3 * u ^ 2) (P_10 3 * u ^ 3) +
        min (b1_10 4 * u ^ 2) (P_10 4 * u ^ 4) +
        min (b1_10 5 * u ^ 2) (P_10 5 * u ^ 5) +
        min (b1_10 6 * u ^ 2) (P_10 6 * u ^ 6) +
        min (b1_10 7 * u ^ 2) (P_10 7 * u ^ 7) +
        min (b1_10 8 * u ^ 2) (P_10 8 * u ^ 8) +
        min (b1_10 9 * u ^ 2) (P_10 9 * u ^ 9) +
        min (b1_10 10 * u ^ 2) (P_10 10 * u ^ 10)) ≤ R1_10 u := by
      linarith [hmin2, min_le_right (b1_10 3 * u ^ 2) (P_10 3 * u ^ 3),
        min_le_right (b1_10 4 * u ^ 2) (P_10 4 * u ^ 4),
        min_le_right (b1_10 5 * u ^ 2) (P_10 5 * u ^ 5),
        min_le_right (b1_10 6 * u ^ 2) (P_10 6 * u ^ 6),
        min_le_right (b1_10 7 * u ^ 2) (P_10 7 * u ^ 7),
        min_le_right (b1_10 8 * u ^ 2) (P_10 8 * u ^ 8),
        min_le_right (b1_10 9 * u ^ 2) (P_10 9 * u ^ 9),
        min_le_right (b1_10 10 * u ^ 2) (P_10 10 * u ^ 10)]
    exact le_trans hle (le_max_left _ _)
  · by_cases h2 : u ≤ 4 / 5
    · have hpos := piece2_pos u ⟨by linarith, h2⟩
      have hmul : 0 ≤ u ^ 2 * piece2_s.toRealPoly.eval u := mul_nonneg hu2 (le_of_lt hpos)
      rw [piece2_eval_eq] at hmul
      have hle : 1 + (min (b1_10 2 * u ^ 2) (P_10 2 * u ^ 2) +
          min (b1_10 3 * u ^ 2) (P_10 3 * u ^ 3) +
          min (b1_10 4 * u ^ 2) (P_10 4 * u ^ 4) +
          min (b1_10 5 * u ^ 2) (P_10 5 * u ^ 5) +
          min (b1_10 6 * u ^ 2) (P_10 6 * u ^ 6) +
          min (b1_10 7 * u ^ 2) (P_10 7 * u ^ 7) +
          min (b1_10 8 * u ^ 2) (P_10 8 * u ^ 8) +
          min (b1_10 9 * u ^ 2) (P_10 9 * u ^ 9) +
          min (b1_10 10 * u ^ 2) (P_10 10 * u ^ 10)) ≤ R1_10 u := by
        linarith [hmin2, min_le_right (b1_10 3 * u ^ 2) (P_10 3 * u ^ 3),
          min_le_right (b1_10 4 * u ^ 2) (P_10 4 * u ^ 4),
          min_le_right (b1_10 5 * u ^ 2) (P_10 5 * u ^ 5),
          min_le_right (b1_10 6 * u ^ 2) (P_10 6 * u ^ 6),
          min_le_right (b1_10 7 * u ^ 2) (P_10 7 * u ^ 7),
          min_le_left (b1_10 8 * u ^ 2) (P_10 8 * u ^ 8),
          min_le_left (b1_10 9 * u ^ 2) (P_10 9 * u ^ 9),
          min_le_left (b1_10 10 * u ^ 2) (P_10 10 * u ^ 10)]
      exact le_trans hle (le_max_left _ _)
    · by_cases h3 : u ≤ 1
      · have hpos := piece3_pos u ⟨by linarith, h3⟩
        have hmul : 0 ≤ u ^ 2 * piece3_s.toRealPoly.eval u := mul_nonneg hu2 (le_of_lt hpos)
        rw [piece3_eval_eq] at hmul
        have hle : 1 + (min (b1_10 2 * u ^ 2) (P_10 2 * u ^ 2) +
            min (b1_10 3 * u ^ 2) (P_10 3 * u ^ 3) +
            min (b1_10 4 * u ^ 2) (P_10 4 * u ^ 4) +
            min (b1_10 5 * u ^ 2) (P_10 5 * u ^ 5) +
            min (b1_10 6 * u ^ 2) (P_10 6 * u ^ 6) +
            min (b1_10 7 * u ^ 2) (P_10 7 * u ^ 7) +
            min (b1_10 8 * u ^ 2) (P_10 8 * u ^ 8) +
            min (b1_10 9 * u ^ 2) (P_10 9 * u ^ 9) +
            min (b1_10 10 * u ^ 2) (P_10 10 * u ^ 10)) ≤ R2_10 u := by
          linarith [hmin2, min_le_right (b1_10 3 * u ^ 2) (P_10 3 * u ^ 3),
            min_le_right (b1_10 4 * u ^ 2) (P_10 4 * u ^ 4),
            min_le_right (b1_10 5 * u ^ 2) (P_10 5 * u ^ 5),
            min_le_left (b1_10 6 * u ^ 2) (P_10 6 * u ^ 6),
            min_le_left (b1_10 7 * u ^ 2) (P_10 7 * u ^ 7),
            min_le_left (b1_10 8 * u ^ 2) (P_10 8 * u ^ 8),
            min_le_left (b1_10 9 * u ^ 2) (P_10 9 * u ^ 9),
            min_le_left (b1_10 10 * u ^ 2) (P_10 10 * u ^ 10)]
        exact le_trans hle (le_max_right _ _)
      · have hpos := piece4_pos u ⟨by linarith, by rw [← uMax10_eq]; exact hu.2⟩
        have hmul : 0 ≤ u ^ 2 * piece4_s.toRealPoly.eval u := mul_nonneg hu2 (le_of_lt hpos)
        rw [piece4_eval_eq] at hmul
        have hle : 1 + (min (b1_10 2 * u ^ 2) (P_10 2 * u ^ 2) +
            min (b1_10 3 * u ^ 2) (P_10 3 * u ^ 3) +
            min (b1_10 4 * u ^ 2) (P_10 4 * u ^ 4) +
            min (b1_10 5 * u ^ 2) (P_10 5 * u ^ 5) +
            min (b1_10 6 * u ^ 2) (P_10 6 * u ^ 6) +
            min (b1_10 7 * u ^ 2) (P_10 7 * u ^ 7) +
            min (b1_10 8 * u ^ 2) (P_10 8 * u ^ 8) +
            min (b1_10 9 * u ^ 2) (P_10 9 * u ^ 9) +
            min (b1_10 10 * u ^ 2) (P_10 10 * u ^ 10)) ≤ R2_10 u := by
          linarith [hmin2, min_le_left (b1_10 3 * u ^ 2) (P_10 3 * u ^ 3),
            min_le_left (b1_10 4 * u ^ 2) (P_10 4 * u ^ 4),
            min_le_left (b1_10 5 * u ^ 2) (P_10 5 * u ^ 5),
            min_le_left (b1_10 6 * u ^ 2) (P_10 6 * u ^ 6),
            min_le_left (b1_10 7 * u ^ 2) (P_10 7 * u ^ 7),
            min_le_left (b1_10 8 * u ^ 2) (P_10 8 * u ^ 8),
            min_le_left (b1_10 9 * u ^ 2) (P_10 9 * u ^ 9),
            min_le_left (b1_10 10 * u ^ 2) (P_10 10 * u ^ 10)]
        exact le_trans hle (le_max_right _ _)

end CholletOrder10.SmallEntry10
