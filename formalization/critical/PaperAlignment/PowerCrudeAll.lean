import PaperAlignment.PowerCrudeGlobal
import PaperAlignment.PowerCrudeIdle
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcAllFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



/-- This form includes vanishing bare velocities and requires no
separate bound on the normalization used by the clipped rows. -/
theorem T_crude_all (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (hp : 0 < p) :
    ∃ γ > (0:ℝ), ∃ c : ℝ, 0 < c ∧ ∀ M₀ : ℝ, ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        d.AnyRadius X (2*p) (Real.exp (c*A)*H) ∧ d.AnyRadius X p (Real.exp (c*A)*H) ∧
        d.MotionCells X (2*p) (Real.exp (c*A)*H) ∧ d.MotionCells X p (Real.exp (c*A)*H) ∧
        d.TailAt X p H γ c := by

  obtain ⟨γ,hγ,c,hc,h⟩ := T_crude W φ m B family hp
  refine ⟨γ,hγ,c,hc,?_⟩
  intro M₀
  filter_upwards [h M₀,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (Room.crudeReserve q B)),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (3*crudeRowRate β))] with N he hr hl
  intro A θ M C J s w d hM g hw hv X H hf
  by_cases hn : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · have hH : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
    have hu := Real.exp_le_exp.mpr d.fit.low
    have hh : d.Higher X (2*p) 0 0 := d.inert hn le_rfl
    have hd : d.AllRadii X (2*p) (Real.exp ((0+4)*A)*0) := d.all_radii hh (by omega) (hr.trans hu) (hl.trans hu)
    rw [mul_zero] at hd
    have hm : d.MotionCells X (2*p) 0 := d.motion_cells_idle hp X hn
    have hinn : 0 ≤ Real.exp (c*A)*H := by positivity
    refine ⟨d.any_radius hd hinn,d.any_radius hd.lower_order hinn,?_,?_,?_⟩
    · intro i hi r y j
      exact (hm hi y j).mono hinn
    · intro i hi r y j
      exact ((hm hi y j).limit (by omega)).mono hinn
    intro k hk j hj t ht _ _ x u hu
    have hb := ((d.any_radius hd le_rfl hk hj ht).2 x).mono
      (show 0 ≤ Real.exp (c*A-γ*u)*H by positivity)
    refine ⟨fun _ r hr => hb.limit hr,fun _ => 0,measurable_const,fun r hr => ?_⟩
    simp only [sub_zero]
    exact hb.limit hr
  exact he d hM g hw hv X hf ((balancing_norm s.pos.le hn).trans hf)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
