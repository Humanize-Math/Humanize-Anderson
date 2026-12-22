import Critical.TangentDuoSpinTrack
import Critical.TangentDuoSpinResponse
import Critical.AnnulusFreeApertureBounds
import Critical.AnnulusFreeApertureCommutation
import Critical.AnnulusFreeApertureCash
import Critical.AnnulusEvenSums

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinPairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
set_option maxRecDepth 3500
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

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance duoSpinPairSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinPairBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


local notation "r₁" => b.grid.scale i
local notation "q₁" => s.flat_shot b.grid i


local notation "S₁" => Real.exp (-256*((historyExponent m+62)*A))
local notation "M₀" => Real.exp ((historyExponent m+18)*A)

variable {j : ℕ} {Y : ℝ}

variable {D' η G' Q J₀ : ℝ} {t : UnitTorus}

omit [Nonempty Ω] in
theorem spin_measured_basis (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)] (v : View (b.grid.cells ⟨j,hj⟩) A θ)
    (t : UnitTorus) {H₁ : Set (ℕ → Ω)} (hh : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hH : MeasurableSet H₁) (hl : 1 ≤ Real.log A)
    (hpatt : ApertureBounds (ν₀) t ((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)) η G' κ Q D' (b.spinRate hj t) (b.fullSpin hj v t))
    (hunit : ∀ i, ‖b.spinBasis hj t i‖ ≤ 1) {ε : ℝ}
    (he : (2*Q*1) * decayPrice hpatt.decay + ((b.grid.cells ⟨j,hj⟩):ℝ)^4 * (3*(Real.sqrt (D'*G'/(η/2))*(G'*1))) ≤ ε) :
    Rectangle (ν₀) t (fun i j' z => b.spinScreen hj t H₁ ((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)) η j' z (b.spinBasis hj t i) -
      v.raw t (b.turnTest j z (b.spinBasis hj t i)) j') ε := by
  simp_rw [←v.rawForm_apply]
  refine hpatt.rectangle (Y:=fun i (_ : ℕ → Ω) => b.spinBasis hj t i) (r:=OffBall.regions W)
    (fun V => (OffBall.rawInfo W V).le) (b.spinRate_integrable hj t) hh hH
    (fun i => Even.Bound.constant (hunit i)) (fun _ => stronglyMeasurable_const) ?_ zero_le_one he
  intro k
  have hn : (0:ℝ) < b.grid.cells ⟨j,hj⟩ := by exact_mod_cast NeZero.pos _
  have hx : 0 < Real.log A := zero_lt_one.trans_le hl
  have hi : ((b.grid.cells ⟨j,hj⟩):ℝ)⁻¹/2 ≤ ((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ))/16 := by
    rw [←one_div,div_right_comm,div_right_comm (c₁*Real.log A)]
    refine div_le_div_of_nonneg_right ?_ hn.le
    linarith only [hl,mul_nonneg (abs_nonneg D₀) hx.le]
  refine .of_forall fun _ l => ?_
  change Supported (Tangent.Cylindrical.Local.test (last) (tile t k) ((b.grid.cells ⟨j,hj⟩):ℝ)⁻¹ l) _
  rw [Tangent.Cylindrical.Local.test,oneSlot_apply]
  split
  · exact cell_support _ _ (ball_subset_closedBall.trans (closedBall_subset_closedBall hi))
  filter_upwards [show ⇑(0:RealTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 from
    Lp.coeFn_zero ℝ 2 _] with z hz
  exact fun _ => hz

theorem spin_measured_primitive (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)] (v : View (b.grid.cells ⟨j,hj⟩) A θ)
    (X : Column) (t : UnitTorus) {H₁ : Set (ℕ → Ω)} (hh : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hH : MeasurableSet H₁) (hl : 1 ≤ Real.log A)
    (hpatt : ApertureBounds (ν₀) t ((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)) η G' κ Q D' (b.spinRate hj t) (b.fullSpin hj v t))
    (hp : ∀ i, Bill (ν₀) (fun z =>
      ‖Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hj X t i z‖) J₀)
    (hj₀ : 0 ≤ J₀) {ε : ℝ}
    (he : (2*Q*J₀) * decayPrice hpatt.decay + ((b.grid.cells ⟨j,hj⟩):ℝ)^4 * (3*(Real.sqrt (D'*G'/(η/2))*(G'*J₀))) ≤ ε) :
    let Y := fun i z => Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hj X t i z
    Rectangle (ν₀) t (fun i j' z => b.spinScreen hj t H₁ ((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)) η j' z (Y i z) -
      v.raw t (b.turnTest j z (Y i z)) j') ε := by
  intro Y
  have hn : (0:ℝ) < b.grid.cells ⟨j,hj⟩ := by exact_mod_cast NeZero.pos _
  have hx : 0 < Real.log A := zero_lt_one.trans_le hl
  have hw : 16*(D₀*Real.log A)/((b.grid.cells ⟨j,hj⟩):ℝ) ≤ ((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ))/16 := by
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hn.le
    linarith only [hl,mul_le_mul_of_nonneg_right (le_abs_self D₀) hx.le]
  simp_rw [←v.rawForm_apply]
  refine hpatt.rectangle (Y:=Y) (r:=OffBall.regions W)
    (fun V => (OffBall.rawInfo W V).le) (b.spinRate_integrable hj t) hh hH ?_
    (fun i => (b.spin_inside hj X t i hw).const_smul (Shot.factor A (r₀) w.2.1.2.1 X))
    ?_ hj₀ he
  · intro i
    refine ⟨hj₀,(b.spin_projected_mem hj X t i).1,?_⟩
    rw [←eLpNorm_norm]
    exact (hp i).bound
  intro k
  filter_upwards [b.spin_support hj X t k hw] with z hz
  intro l
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  change Supported (c • b.spinGradient hj X t k z l) _
  filter_upwards [hz l,Lp.coeFn_smul c (b.spinGradient hj X t k z l)] with y hy hy'
  intro h'
  rw [hy',Pi.smul_apply,hy h',smul_zero]

variable {b}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem SpinRates.aperture (hj : j < endIndex) {v : View (b.grid.cells ⟨j,hj⟩) A θ} {t : UnitTorus}
    (hpatt : b.SpinRates hj v t g κ)
    (hr : SpinTowerBudget h) (h₁ : Reading.report_bound.choose ≤ A) (hq : Shortage A θ D₀)
    (hu : θ ≤ 1) (hg : 0 < g) :
    ApertureBounds (ν₀) t ((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)) ((K₀)/8*g) (M₀) κ (g/A^11) (S₁)
      (b.spinRate hj t) (b.fullSpin hj v t) := by
  have hn := zero_lt_one.trans_le hq.large
  have hc := zero_lt_one.trans_le hq.low
  refine ⟨by positivity,by positivity,hpatt.positive,by positivity,
    fun i => .of_forall fun z => b.spin_maximum hr hj h₁ hq hu t i z,hpatt.rare,?_,?_,?_⟩
  · exact fun i k _ => (hpatt.cut i k).mono (by linarith only [(hpatt.cut i k).pos])
  · exact fun i k hi => crossed_bound (F:=b.spinRate hj t k) (G:=b.fullSpin hj v t k)
      (hpatt.cut i k) (hpatt.outside i k hi)
  exact fun i k hi => (hpatt.outside i k hi).mono (by linarith only [(hpatt.outside i k hi).pos])


theorem SpinRates.pair (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    {v : View (b.grid.cells ⟨j,hj⟩) A θ} (hpatt : b.SpinRates hj v t g κ)
    (hr : SpinTowerBudget h) (h₁ : Reading.report_bound.choose ≤ A) (hq : Shortage A θ D₀)
    (hu : θ ≤ 1) (hg : 0 < g) (ha : 1 ≤ g*A)
    (hn : 64 ≤ A) (hl : 400 ≤ Real.log A)
    (hh : 0 ≤ H) (hD : (load₀).D j X ≤ H)
    (hi : b.SpinSupply hj X H t) {H₁ : Set (ℕ → Ω)}
    (hm : MeasurableSet H₁) (he : ∀ᵐ z ∂ν₀, z ∈ H₁) :
    let Y := fun i z => Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hj X t i z
    let V := b.spinScreen hj t H₁ ((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)) ((K₀)/8*g)
    Rectangle (ν₀) t (fun i j' z => V j' z (b.spinBasis hj t i) -
      v.raw t (b.turnTest j z (b.spinBasis hj t i)) j') (g/A^6) ∧
    Rectangle (ν₀) t (fun i j' z => V j' z (Y i z) -
      v.raw t (b.turnTest j z (Y i z)) j') (g*H/A^6/4) := by
  intro Y V
  have hn' := zero_lt_one.trans_le hq.large
  have hu' := hpatt.aperture hj hr h₁ hq hu hg
  have hh' := aperture_rare hn le_rfl (historyExponent_nonneg m) ha hq.low
    (Nat.cast_nonneg _) (b.spin_order_high hj hl)
  have he' := aperture_rate (Q:=g/A^11) hn hg.le (decayPrice_nn hpatt.positive) hpatt.small le_rfl hh'
  constructor
  · refine b.spin_measured_basis hj v t he hm hq.scale hu' (fun k => (test_one (last) (FreeSum.tile t k)
      (inv_pos.mpr (show (0:ℝ) < b.grid.cells ⟨j,hj⟩ by exact_mod_cast NeZero.pos _))).le) ?_
    simp only [mul_one]
    exact he'.trans (div_le_div_of_nonneg_left hg.le (by positivity)
      (pow_le_pow_right₀ hq.large (by decide)))
  have hb : 0 ≤ (load₀).D j X + Board.reserve A H/2 :=
    add_nonneg ENNReal.toReal_nonneg (by unfold Board.reserve; positivity)
  have hb' : (load₀).D j X + Board.reserve A H/2 ≤ 2*H := by
    have hu'' : A^(1/5000:ℝ)*A^(-1/8:ℝ) ≤ 1 := by
      rw [←Real.rpow_add hn']
      exact Real.rpow_le_one_of_one_le_of_nonpos hq.large (by norm_num)
    unfold Board.reserve
    linarith only [mul_le_mul_of_nonneg_right hu'' hh,hh,hD]
  have hw := mul_nonneg (zero_le_one.trans hq.low) hb
  have hw' := (mul_le_mul (spin_cap hq hu) hb' hb hn'.le).trans_eq
    (by ring : A*(2*H) = 2*A*H)
  refine b.spin_measured_primitive hj v X t he hm hq.scale hu' hi.primitive hw ?_
  have h₀' := aperture_scale hn hg.le hh hw hw' he'
  simpa only [mul_assoc] using h₀'


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
