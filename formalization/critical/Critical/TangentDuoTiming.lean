import Critical.TangentDuoCalibration
import Critical.TangentDuoCell
import Critical.TangentDuoPaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTimingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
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


open Cubic.Warm Even
open Alarm.OffBall Alarm.Selection

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0

/-- A fixed power for the recently added raw coordinates. The only
directional estimate here concerns the marked rows on the retained faces. -/
theorem SensorSetup.terminal_hits {u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ D : ℕ, ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)} {θ D₀ : ℝ}
      (b : FlatBoard h θ D₀), (-A,x,0) ∈ Plate β J A →
      x.2.1^2 * A ≤ 128 → Through (s.sample x) P (-β*A) (2*R) →
      1 ≤ θ*Real.log A → |D₀| ≤ A → ∀ {X : Column} {H : ℝ},
      0 ≤ H → ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ Real.exp (7*A)*H →
      |Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X| ≤ H →
      ∀ {i k o : ℕ}, k ≤ b.grid.part.count →
      (∀ j ∈ Set.Ico i k, b.observedDepth j X (s.flat_shot b.grid j) ≤ A^o * H) →
      ∀ y, Bound ν₀ 128 (fun z =>
        Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X*b.hitSum k X i D y z)
        (A^(4*D+19+(o+13)+1)*H) := by
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [terminal_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hg,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc)] with R hc hs
  filter_upwards [hc,ht.eventually hs] with J hc hs
  intro D
  filter_upwards [hc,hs,account W φ m B,eventually_ge_atTop (128:ℝ),
    FlatBoard.terminal_size W φ m B hnorm (by linarith only [hh]),
    eventual_price (D+1) 16,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))]
    with A hc hs ha hA hz hp he
  intro s x h θ D₀ b hP hq hr hθ hD X H hH hv ht i k o hk hdepth y
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  have hx : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> nlinarith only [hq,hA,mul_le_mul_of_nonneg_right hA (sq_nonneg x.2.1)]
  have hsize := hz b hH hx (X:=X) hv ht
  have hsafe := hs h hs' hr
  have hl : Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X ≤ Real.exp (13*A)*H :=
    ((le_abs_self _).trans ht).trans (le_mul_of_one_le_left hH
      (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) s.pos.le)))
  refine b.paid_hits k X i y hp hθ
    (fun j hj => hc h b.room hP hq hr _ (b.terminal_before (hj.trans_le hk))) hl ?_
  intro j hj y
  have hj' := hj.2.trans_le hk
  have hlt : s.grid.firstFace (b.grid.atTime j) ≤ s.grid.firstFace (-β*A) := by
    have hm := b.terminal_levels hj'.le
    change s.grid.firstFace (b.grid.atTime j) ≤ s.grid.firstFace (b.grid.atTime b.grid.part.count) at hm
    rwa [b.grid.last] at hm
  exact b.terminal_reading_bound (hsize j) (hdepth j hj) hH hD (ha s) he (hsafe _ hlt) y

end Board
end Gauge
end Critical.Shield.Method.Vary
