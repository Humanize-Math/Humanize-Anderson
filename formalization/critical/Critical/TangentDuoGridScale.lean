import Critical.TangentDuoAxes
import Critical.SpatialRestartSlabGrid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "last" => s.grid.firstFace (-β*A)

local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance duoShiftSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoShiftBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}

local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)

theorem grid_price (a : LensCharges q) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H S t : ℝ}, N ≤ A → 0 ≤ H → 0 < S →
      S ≤ Real.exp t^2 → Real.exp t ≤ 1 → S⁻¹ ≤ Real.exp A^6 →
      Real.exp t^2/S ≤ N^(1/500000000:ℝ) →
      liveError A c H (a.D+a.L) a.γ a.T a.ε S ((Real.exp t)^2) +
        shortReadCost a S t (Real.sqrt (Cubic.Warm.reach N)*H) ≤
          Cubic.Warm.reach N*H/(radiusTime t)^3/8 := by
  let L := a.L^2*radialCost a.hκ
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (error_small a c)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (1:ℝ),
    Cubic.Warm.reach_large.eventually (eventually_ge_atTop 1),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/400000000)).eventually
      (eventually_ge_atTop (16*L))]
    with N hn hn' hr he A H S t hA hH hS ht hu hSt hEq
  have ha := hn'.trans hA
  have hp := Real.exp_pos t
  have hc := h₀' A (hn.trans hA) (N:=1) (g:=1) (R:=0) (ρ:=0) (F:=0) le_rfl
    ha (by rw [one_mul]; exact ha) hH hS ht (pow_le_one₀ hp.le hu) hSt
  have hm : Cubic.Warm.loss 1 0 0 (Real.exp t^2) 0 ≤ 2 := by
    simp only [Cubic.Warm.loss,Real.rpow_zero,zero_mul,neg_zero,Real.exp_zero,one_mul]
    linarith only [Real.exp_le_one_iff.mpr (show -(300*(1:ℝ)) ≤ 0 by norm_num)]
  have hL : 16*(L*(Real.exp t^2/S)^5) ≤ Real.sqrt (Cubic.Warm.reach N) := by
    rw [← mul_assoc]
    have hn0 := zero_lt_one.trans_le hn'
    refine (mul_le_mul he (pow_le_pow_left₀ (by positivity) hEq 5)
      (by positivity) (by positivity)).trans_eq ?_
    unfold Cubic.Warm.reach
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0,
      ← Real.rpow_mul hn0.le]
    norm_num
  have hg : L * (Real.exp t^2/S)^5 * Real.sqrt (Cubic.Warm.reach N) ≤ Cubic.Warm.reach N/16 := by
    have hg' := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg (Cubic.Warm.reach N))
    rw [mul_assoc, ←sq,Real.sq_sqrt (zero_le_one.trans hr)] at hg'
    linarith only [hg']
  have hb : shortReadCost a S t (Real.sqrt (Cubic.Warm.reach N)*H) =
      L * (Real.exp t^2/S)^5 * Real.sqrt (Cubic.Warm.reach N)*H/(Real.exp t^2)^3 := by
    unfold shortReadCost L
    field_simp
    ring
  rw [hb]
  unfold radiusTime
  simp only [insertionRate,one_pow,inv_one,one_mul] at hc
  have hf := hc.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hi := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg hH)
    (pow_nonneg (sq_nonneg (Real.exp t)) 3)
  have hj := div_le_div_of_nonneg_right (le_mul_of_one_le_left hH hr)
    (pow_nonneg (sq_nonneg (Real.exp t)) 3)
  let B := Cubic.Warm.reach N*H/(Real.exp t^2)^3
  have hB : 0 ≤ B := (show 0 ≤ H/(Real.exp t^2)^3 by positivity).trans hj
  refine (add_le_add (hf.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hj (by norm_num : (0:ℝ) ≤ 128)) (by norm_num : (0:ℝ) ≤ 2))) hi).trans ?_
  rw [show Cubic.Warm.reach N/16*H/(Real.exp t^2)^3 = B/16 by unfold B; ring]
  change B/128*2+B/16 ≤ B/8
  linarith only [hB]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem grid_scale (h : s.Room w) (r : s.Shot y) (hn : 2 ≤ N)
    (hA : N ≤ A) (hA' : A ≤ 2*N) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (hu : y ≤ t-1) (hlag : t-y ≤ Real.log A/2000000000) :
    let S := (h.contact r.bound r.arc).S
    4*S ≤ Real.exp t^2 ∧ Real.exp t^2/S ≤ N^(1/500000000:ℝ) ∧
    s.grid.firstFace y ≤ l ∧ s.grid.t l ≤ A^(2*1)*s.grid.t (s.grid.firstFace y) := by
  intro S
  have hs : S = Real.exp y^2 := by
    change RealAxis.HeatSymbol.time (-y) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hS : 0 < S := (h.contact r.bound r.arc).positive
  have hN : 1 ≤ N := by linarith
  have ha := hN.trans hA
  have hu' : Real.exp t^2 = Real.exp (2*(t-y))*S := by
    rw [hs,show 2*(t-y) = ((2:ℕ):ℝ)*(t-y) by norm_num,Real.exp_nat_mul,←mul_pow,←Real.exp_add]
    ring_nf
  have hh : Real.exp (2*(t-y)) ≤ N^(1/500000000:ℝ) := by
    refine le_trans (b:=A^(1/1000000000:ℝ)) ?_ ?_
    · rw [Real.rpow_def_of_pos s.pos,Real.exp_le_exp]
      linarith only [hlag]
    have hN' := zero_le_one.trans hN
    refine (Real.rpow_le_rpow s.pos.le (show A ≤ N^2 by nlinarith only [hn,hA']) (by norm_num :
      (0:ℝ) ≤ 1/1000000000)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hN']
    norm_num
  have hh' : Real.exp (2*(t-y)) ≤ A :=
    hh.trans ((Real.rpow_le_self_of_one_le hN (by norm_num)).trans hA)
  have ht₀ := (s.grid.onArc hl.le ht).before
  have hp := (s.grid.onArc r.bound r.arc).after
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at ht₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀
  change S ≤ (1+10*q.setup.δ/2) * s.grid.t (s.grid.firstFace y) at hp
  have hm : 1+10*q.setup.δ/2 ≤ A := by linarith only [s.large,q.setup.step,q.setup.small]
  rw [hu',mul_div_cancel_right₀ _ hS.ne']
  refine ⟨mul_le_mul_of_nonneg_right ?_ hS.le,hh,
    s.grid.first_le ((show y ≤ t by linarith only [hu]).trans ht.2),?_⟩
  · have hx : 2 ≤ Real.exp (t-y) := by linarith only [hu,Real.add_one_le_exp (t-y)]
    rw [two_mul,Real.exp_add]
    nlinarith only [hx]
  rw [hu'] at ht₀
  rw [show 2*1 = (2:ℕ) by decide,sq,mul_assoc]
  exact ht₀.trans (mul_le_mul hh' (hp.trans (mul_le_mul_of_nonneg_right hm
    (s.grid.pos _).le)) hS.le s.pos.le)

def GridOne (k : ℕ) (X : Column) (v : Input) (a N H t : ℝ) : Prop :=
  ∃ y : ℝ, y ≤ t-1 ∧ t-y ≤ Real.log A/2000000000 ∧
    ∃ r : s.Shot y, ∀ p : Ends, Capped ((ν₀).restrict (h.safe (s.grid.firstFace y))) 128
      (fun z => Reading.report (h.contact r.bound r.arc).positive (b.earlierMark k X v a r z) p)
      (Real.sqrt (Cubic.Warm.reach N)*H)

theorem grid_four (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hd : DecisionJets W φ m B) (a₀ : LensCharges q) (c D : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H : ℝ} {w : Input} {s : Gauge W φ m B A}
      {h : s.Room w} {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      N ≤ A → A ≤ 2*N → 0 < H →
      ∀ {k : ℕ} {X : Column} {v : Input} {a : ℝ}, b.EarlierSize k X v a H c →
      ∀ {l : ℕ} (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      t ∈ Set.Ico (-A/100) (-β*A) → h.Activation l (Real.exp (-β*A)) →
      b.GridOne k X v a N H t →
      ∀ p : Ends, dist p.1 p.2 ≤ D*A*Real.exp t →
      let V := h.terminalLive hl.le ht v ((b.terminalMotion k X).response l) a p
      Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe l)) 8 V (Real.exp (β*A/128)*H/(radiusTime t)^3) →
      Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe l)) 4 V (Cubic.Warm.reach N*H/(radiusTime t)^3/4) := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and (Room.terminal_faults (W:=W) (φ:=φ) (B:=B) m 1))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (100:ℝ),
    eventually_ge_atTop (1/β),eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (2*D),eventually_ge_atTop (2*Real.pi/β),
    eventually_ge_atTop (2048/β),grid_price a₀ c]
    with N hn₀ hn hN he hD hπ h₂ hc A H w s h θ D₀ b hs hn' hn'' hH
      k X v a hv l hl t ht hy hact hrow p hp V h₈
  obtain ⟨hr,hh⟩ := h₀' A (hn₀.trans hn')
  specialize hr s
  have hβ : 1/β ≤ Real.exp A := (hN.trans hn').trans (by linarith only [Real.add_one_le_exp A])
  have hq := q.beta
  have ha := s.pos
  have hn₂ : 1 ≤ N := by linarith only [hn]
  have hA := hn₂.trans hn'
  have hd' : D*A*Real.exp t ≤ A^3*Real.exp t/2 := by
    have hh := mul_le_mul_of_nonneg_right (hD.trans hn') ha.le
    have hh' : 2*(D*A) ≤ A^3 := by
      linarith only [hh,pow_le_pow_right₀ hA (by decide : 2 ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_right hh' (Real.exp_pos t).le]
  have hsmall : Alarm.Thermal.Slender t := by
    have hπ' := (div_le_iff₀ hq).mp (hπ.trans hn')
    refine ⟨Real.exp_le_one_iff.mpr (by nlinarith only [hy.2,ha,hq]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',hy.2,Real.add_one_le_exp (-t)]
  obtain ⟨y,hlo,hhi,r,hrow⟩ := hrow
  obtain ⟨hb,hb',hi,hgap⟩ := grid_scale h r he hn' hn'' hl ht hlo hhi
  have hs₀ : (h.contact r.bound r.arc).S⁻¹ ≤ Real.exp A^6 := by
    have hh' := hr.2.2 h r.bound r.arc
    change (RealAxis.HeatSymbol.time (-y))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hh'.start
  have hY : HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict
      (h.safe (s.grid.firstFace y))) (b.earlierMark k X v a r)
      (h.contact r.bound r.arc).positive (Real.sqrt (Cubic.Warm.reach N)*H) :=
    ⟨b.earlier_measured k X v a r,by positivity,hrow⟩
  have h₄ := hv.short hd hs r hi hl ht hr hβ hsmall a₀ hb hY p (hp.trans hd')
  obtain ⟨E,hE,hp',h₀''⟩ := hh h hl ht hact hgap p.1
  have hsub : h.safe l ∩ Eᶜ ⊆ terminalCalm h (s.grid.firstFace y) l p.1 t :=
    fun z hz => ⟨hz.1,h₀'' z hz.2⟩
  have hS := (h.contact r.bound r.arc).positive
  have hcost := hc hn' hH.le hS (by linarith only [hb,hS]) hsmall.1 hs₀ hb'
  have hβ' : 2048 ≤ β*A := by linarith only [(div_le_iff₀ hq).mp (h₂.trans hn')]
  refine (Twin.restored (A:=β*A) h₈ (h.safe_meas hl.le) hE hsub ?_
    (h₄.mono hcost) (short_margin hβ' hn₂ hH.le t)).mono (le_of_eq (by ring))
  exact (le_mul_of_one_le_left measureReal_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hp'

local notation "η₁" => (1/100000000 : ℝ)

/- A coarse time just before the point at distance 32 log A remains
far enough behind the terminal heat, and the gap in fine steps is bounded. -/
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem grid_past_time (h : s.Room w) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (r : s.Shot y) (hy : y ∈ Icc (t-33*Real.log A) (t-32*Real.log A)) :
    let S := (h.contact r.bound r.arc).S
    (head₁) ≤ l ∧ s.grid.t l ≤ A^68*s.grid.t (head₁) ∧
    A^32*Real.exp y ≤ Real.exp t ∧ 4*S ≤ Real.exp t^2 ∧ Real.exp t^2/S ≤ A^66 := by
  intro S
  have ha : 1 ≤ A := by linarith only [s.large]
  have hs : y ≤ t := hy.2.trans (sub_le_self _ (mul_nonneg (by norm_num) (Real.log_nonneg ha)))
  have he (n : ℕ) : A^n*Real.exp y = Real.exp (n*Real.log A+y) := by
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log s.pos]
  have he₁ : A^32*Real.exp y ≤ Real.exp t := by
    rw [he,Real.exp_le_exp]
    norm_num
    linarith only [hy.2]
  have he₂ : Real.exp t ≤ A^33*Real.exp y := by
    rw [he,Real.exp_le_exp]
    norm_num
    linarith only [hy.1]
  have hS : S = Real.exp y^2 := by
    change RealAxis.HeatSymbol.time (-y) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hh : Real.exp t^2 ≤ A^66*S := by
    refine (pow_le_pow_left₀ (Real.exp_pos _).le he₂ 2).trans_eq ?_
    rw [hS,mul_pow,←pow_mul]
  have ht₀ := (s.grid.onArc hl.le ht).before
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at ht₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀
  have hp := (s.grid.onArc r.bound r.arc).after
  change S ≤ (1+10*q.setup.δ/2) * s.grid.t (head₁) at hp
  have hm : 1+10*q.setup.δ/2 ≤ A := by linarith only [s.large,q.setup.step,q.setup.small]
  refine ⟨s.grid.first_le (hs.trans ht.2),?_,he₁,?_,
    (div_le_iff₀ (h.contact r.bound r.arc).positive).mpr hh⟩
  · refine (ht₀.trans hh).trans ((mul_le_mul_of_nonneg_left hp (pow_nonneg s.pos.le 66)).trans ?_)
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (s.grid.pos _).le
    exact (mul_le_mul_of_nonneg_left hm (pow_nonneg s.pos.le 66)).trans
      ((pow_succ A 66).symm.le.trans (pow_le_pow_right₀ ha (by decide)))
  have hu : 2 ≤ A^32 := (show 2 ≤ A by linarith only [s.large]).trans
    (le_self_pow₀ ha (by decide : (32:ℕ) ≠ 0))
  rw [hS,show (4:ℝ) = 2^2 by norm_num,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right hu
    (Real.exp_pos _).le).trans he₁) _

theorem grid_budget (a₀ : LensCharges q) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H S t R Y ρ F : ℝ}, 1 ≤ N → N ≤ A → A ≤ 2*N →
      0 ≤ H → 0 < S → Real.exp t ≤ 1 → S ≤ (Real.exp t)^2 →
      S⁻¹ ≤ Real.exp A^6 → (Real.exp t)^2/S ≤ A^66 → 0 ≤ Y →
      Y ≤ Real.exp (a₀.κ/12000*N^((η₁)/2))*H →
      1 ≤ F → ρ ≤ a₀.κ/6000 → Cubic.Warm.zone N F (η₁) (radiusTime t) ≤ R →
      transferCost a₀ A c H S t Y R ≤
        Cubic.Warm.reach N*H/(radiusTime t)^3/4*Cubic.Warm.loss N ρ F (radiusTime t) R/8 := by
  filter_upwards [transfer_budget a₀ (θ:=(η₁)) (by norm_num) 66 c]
    with N hc A H S t R Y ρ F hn hl hu hH hS ht hSt hi hS' hY hy hF hρ hz
  have hn' := zero_lt_one.trans_le hn
  have hh := hc hn hl hu (g:=1) (by rw [one_mul]; exact hn.trans hl) hH hS ht hSt hi hS' hY hy hF hρ hz
  refine hh.trans ?_
  have hi' : insertionRate N ≤ Cubic.Warm.reach N := by
    unfold insertionRate Cubic.Warm.reach
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hn)).trans (Real.one_le_rpow hn (by norm_num))
  have hL : 0 ≤ Cubic.Warm.loss N ρ F (radiusTime t) R := by unfold Cubic.Warm.loss; positivity
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL) (by norm_num)
  rw [one_pow,mul_one]
  have hb : 0 ≤ Cubic.Warm.reach N := by unfold Cubic.Warm.reach; positivity
  have hp := mul_le_mul_of_nonneg_right hi' hH
  linarith only [div_le_div_of_nonneg_right hp (by unfold radiusTime; positivity : 0 ≤ (radiusTime t)^3),
    show 0 ≤ Cubic.Warm.reach N*H/(radiusTime t)^3 by unfold radiusTime; positivity]
/-- On a quiet interval of length at least 32 log A a single row at its left edge pays
for the two local tests, one on the original sample, the other on twins. -/
theorem grid_quiet (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hd : DecisionJets W φ m B)
    (a₀ : LensCharges q) (hθ : 0 < θ) (c D : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H F ρ : ℝ} {w : Input} {s : Gauge W φ m B A}
      {h : s.Room w} {D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      N ≤ A → A ≤ 2*N → A ≤ -w.1 → 0 < H → 1 ≤ F → ρ ≤ a₀.κ/6000 →
      ∀ {k : ℕ} {X : Column} {v : Input} {a : ℝ}, b.EarlierSize k X v a H c →
      ∀ {l : ℕ} (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      t ∈ Set.Ico (-A/100) (-β*A) → s.grid.firstFace (b.grid.atTime k) ≤ l →
      ∀ {y : ℝ}, y ∈ Icc (t-33*Real.log A) (t-32*Real.log A) → ∀ r : s.Shot y,
      HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe (s.grid.firstFace y))) (b.earlierMark k X v a r) (h.contact r.bound r.arc).positive
        (Real.exp (a₀.κ/12000*N^((η₁)/2))*H) →
      ∀ p : Ends, dist p.1 p.2 ≤ D*A*Real.exp t →
      h.QuietWindow 34 l (h.terminalLive hl.le ht v ((b.terminalMotion k X).response l) a p)
        p N (η₁) θ ρ F t H D := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 ((earlier_test q Ω a₀ c D).and terminal_log)
  obtain ⟨A₁,h₁'⟩ := eventually_atTop.1 (switch_ready W φ m B)
  have he := tendsto_rpow_atTop (half_pos hθ)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop A₁,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (1/β),eventually_ge_atTop m.dependency,
    eventually_ge_atTop (2*D),eventually_ge_atTop (2*Real.pi/β),
    he.eventually (eventually_ge_atTop (2*φ.radius)),
    he.eventually (eventually_ge_atTop m.d.φ.radius),grid_budget a₀ c]
    with N hn₀ hn₁ hn hN ha hD hπ hφ hm hc A H F ρ w s h D₀ b hs hn' hA hw hH hF hρ
      k X v a hv l hl t ht hy hk y hy' r hrow p hp R hz hR hu
  obtain ⟨hi,hgap,hlag,hb,hb'⟩ := grid_past_time h hl ht r hy'
  refine ⟨_,hi,hgap,?_⟩
  intro S T
  have hr := h₁' A (hn₁.trans hn') s
  have hβ : 1/β ≤ Real.exp A := (hN.trans hn').trans (by linarith only [Real.add_one_le_exp A])
  have hq := q.beta
  have ha' := s.pos
  have hn₂ : 1 ≤ N := by linarith only [hn]
  have hA' := hn₂.trans hn'
  have hn₃ := zero_lt_one.trans_le hn₂
  have hd' : D*A*Real.exp t ≤ A^3*Real.exp t/2 := by
    have hh := mul_le_mul_of_nonneg_right (hD.trans hn') ha'.le
    have hh' : 2*(D*A) ≤ A^3 := by
      linarith only [hh,pow_le_pow_right₀ hA' (by decide : 2 ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_right hh' (Real.exp_pos t).le]
  have hsmall : Alarm.Thermal.Slender t := by
    have hπ' := (div_le_iff₀ hq).mp (hπ.trans hn')
    refine ⟨Real.exp_le_one_iff.mpr (by nlinarith only [hy.2,ha',hq]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',hy.2,Real.add_one_le_exp (-t)]
  have hs₀ : (h.contact r.bound r.arc).S⁻¹ ≤ Real.exp A^6 := by
    have hh' := hr.2.2 h r.bound r.arc
    change (RealAxis.HeatSymbol.time (-y))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hh'.start
  let Y := Real.exp (a₀.κ/12000*N^((η₁)/2))*H
  have hY : H ≤ Y := by
    have := a₀.hκ
    exact le_mul_of_one_le_left hH.le (Real.one_le_exp_iff.mpr (by positivity))
  obtain ⟨h₀'',hlog⟩ := h₀' A (hn₀.trans hn')
  have hz' := narrow_zone (θ:=(η₁)) (by norm_num) (Real.exp_pos t) hn₂ hF hz
  have hR' : R ≤ A^3*Real.exp t := by linarith only [Real.exp_pos t,hz',hR,hd']
  have hv' := h₀'' b hr r hv hH hY hrow
    (by linarith only [hy.2,hy'.2,Real.log_nonneg hA']) hlag hz' hR.le
  have hp' := Real.rpow_le_rpow hn₃.le hn' (half_pos hθ).le
  have f := b.terminal_past hlog hl ht hy.1
  have hfr := s.grid.first_le (hy'.2.trans f.arc.2)
  have he' := b.terminal_agree hd hs k X v a hw hl ht hk hθ (hφ.trans hp') (hm.trans hp')
    (ha.trans hn') hu p.1 f hR'
  have sub {z : ℕ → Ω} (hz : Rest h (s.grid.firstFace y) l p.1 (A^3*Real.exp t) z) :
      Rest h (s.grid.firstFace (t-32*Real.log A)) l p.1 (A^3*Real.exp t) z :=
    fun j hj => hz j (Finset.mem_Ico.mpr
      ⟨hfr.trans (Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2⟩)
  obtain ⟨hcost,hcost'⟩ := b.earlier_mix hd hs r hi hl ht hw hk hθ (hφ.trans hp')
    (hm.trans hp') (ha.trans hn') hu hv hH hr hβ hsmall a₀ hb hv' p (hp.trans hd')
    (he'.mono fun _ hz h₁ h₂ f h' => (hz h₁.1 h₂.1 (sub h₁.2) (sub h₂.2) f h').1)
  have hp₀ := (h.contact r.bound r.arc).positive
  have hs'' : (h.contact r.bound r.arc).S ≤ Real.exp t^2 := by linarith only [hb,hp₀]
  have hq₀ := hc hn₂ hn' hA hH.le hp₀ hsmall.1 hs'' hs₀ hb' (hH.le.trans hY) le_rfl hF hρ hz
  change transferCost a₀ A c H (h.contact r.bound r.arc).S t Y R ≤ T/8 at hq₀
  refine ⟨fun hxy => (hcost hxy).mono ?_,hcost'.mono ?_⟩
  · have hq₁ := (hcost hxy).pos
    linarith only [hq₀,hq₁]
  linarith only [hq₀]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary


