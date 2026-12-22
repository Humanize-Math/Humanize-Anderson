import Critical.TangentDuoSpinPairing
import Critical.TangentDuoSpinMaterial
import Critical.AnnulusFreeProbe
import Critical.AnnulusFreeBalanced

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinBeamsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinBeamsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinBeamsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem beams_basis (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    (t : UnitTorus) (hl : 1 ≤ Real.log A) (k : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) :
    ∀ a, Supported (b.spinBasis hj t k a) (closedBall (tile t k) ((((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))/16)) := by
  have hn : (0:ℝ) < b.grid.cells ⟨j,hj⟩ := by exact_mod_cast NeZero.pos _
  have hx : 0 < Real.log A := zero_lt_one.trans_le hl
  have hi : ((b.grid.cells ⟨j,hj⟩):ℝ)⁻¹/2 ≤ (((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))/16 := by
    rw [←one_div,div_right_comm,div_right_comm (c₁*Real.log A)]
    refine div_le_div_of_nonneg_right ?_ hn.le
    linarith only [hl,mul_nonneg (abs_nonneg D₀) hx.le]
  intro l
  change Supported (Tangent.Cylindrical.Local.test ((last)) (tile t k) ((b.grid.cells ⟨j,hj⟩):ℝ)⁻¹ l) _
  rw [Tangent.Cylindrical.Local.test,oneSlot_apply]
  split
  · exact cell_support _ _ (ball_subset_closedBall.trans (closedBall_subset_closedBall hi))
  filter_upwards [show ⇑(0:RealTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 from
    Lp.coeFn_zero ℝ 2 _] with z hz
  exact fun _ => hz

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem beams_radius (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)] (hl : 1 ≤ Real.log A) :
    16*(D₀*Real.log A)/((b.grid.cells ⟨j,hj⟩):ℝ) ≤ (((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))/16 := by
  have hn : (0:ℝ) < b.grid.cells ⟨j,hj⟩ := by exact_mod_cast NeZero.pos _
  have hx : 0 < Real.log A := zero_lt_one.trans_le hl
  rw [div_right_comm]
  refine div_le_div_of_nonneg_right ?_ hn.le
  linarith only [hl,mul_le_mul_of_nonneg_right (le_abs_self D₀) hx.le]

theorem beams_primitive (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    (X : Column) (t : UnitTorus) (hl : 1 ≤ Real.log A) :
    ∀ᵐ z ∂ν₀, ∀ k a, Supported (((Shot.factor A (r₀) w.2.1.2.1 X) • b.spinGradient hj X t k z) a)
      (closedBall (tile t k) ((((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))/16)) := by
  have hw := b.beams_radius hj hl
  apply ae_all_iff.2
  intro k
  filter_upwards [b.spin_support hj X t k hw] with z hz
  intro l
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  change Supported (c • b.spinGradient hj X t k z l) _
  filter_upwards [hz l,Lp.coeFn_smul c (b.spinGradient hj X t k z l)] with y hy hy'
  intro h'
  rw [hy',Pi.smul_apply,hy h',smul_zero]

theorem beams_budget (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    (t : UnitTorus) (hl : 1 ≤ Real.log A) (hpatt : b.SpinSupply hj X H t) (hq : Shortage A θ D₀)
    (hc : Clearance A θ (c₁) (b.grid.cells ⟨j,hj⟩) (L₁)) (hg : 0 < g) (hr : 0 ≤ ((load₀).D j X + Board.reserve A H/2))
    (hd : g/4 ≤ |b.spinDen j|) (I : Finset (FreeSum.Cell (b.grid.cells ⟨j,hj⟩))) (hi : (I.card:ℝ) ≤ Q₀) :
    FreeSum.Bill (ν₀) (localEnvelope (b.ready.cells ⟨j,hj⟩)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X) * b.spinValue hj X t i z) (b.spinNoise hj t)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X) • b.spinGradient hj X t i z) I (b.spinDen j))
      ((Q₀)^6*((A^θ)⁻¹*(((load₀).D j X + Board.reserve A H/2))/g)) := by
  refine Response.envelope_price (b.ready.cells ⟨j,hj⟩) hc hr ?_
    hd hi hq.low hq.square hg
      (hpatt.signal.set_price (mul_nonneg (Real.rpow_nonneg s.pos.le _) hr)
        (fun i => (hpatt.signal.bill i).mono (div_le_self (mul_nonneg (Real.rpow_nonneg s.pos.le _) hr)
          (by norm_num))))
      hpatt.noise hpatt.primitive ?_
  · intro i k
    exact hc.separation.trans
      (move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (b.ready.cells ⟨j,hj⟩) k (tile t i))
  intro i _
  have hw := b.beams_radius hj hl
  exact ((b.spin_inside hj X t i (hw.trans
    (by linarith only [hc.width] : (((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))/16 ≤ ((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ))))).const_smul (Shot.factor A (r₀) w.2.1.2.1 X)).norm.measurable

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
