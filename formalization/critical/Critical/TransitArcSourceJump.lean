import Critical.TransitArcSourceFlow
import Critical.TangentFlowWarmColumns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSourceJumpInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


open Outer.Start
local notation "τ₀" => g.grid.logPoint (j+1)

include hw in
theorem mass_jump_value (hj : j < g.grid.k) (s₀ : ℝ) (X : Bloc)
    {Y : ℝ} (hc : Major (Seed.product P) Set.univ 1
      (fun z => ‖(h.jumpInsertion j (forward s₀ x.2.1 X) 0 0).value z‖) Y) :
    ‖Cubic.Feed.Z law₀ (h.records s₀ X (j+1) τ₀) 0 -
      Cubic.Feed.Z law₀ (h.records s₀ X j τ₀) 0‖ ≤ Y := by
  let v := forward s₀ x.2.1 X
  have ha (n : ℕ) (hn : n ≤ g.grid.k) (ht : τ₀ ∈ g.grid.arc n) :
      Integrable (h.records s₀ X n τ₀ 0 0).value law₀ :=
    ((h.active hn ht).admissible (v:=v.2.1) (h.safe_meas hn)
      (h.finite_jet hw hn v) 0 0).bounded.integrable (by simp)
  have he : (h.jumpInsertion j v 0 0).value =
      (h.records s₀ X (j+1) τ₀ 0 0).value - (h.records s₀ X j τ₀ 0 0).value :=
    congrArg Cubic.Slot.value (h.records_gap hj s₀ X 0 0).symm
  have hu : ‖Cubic.avg law₀ (h.jumpInsertion j v 0 0).value‖ ≤ Y := by
    refine Cubic.Warm.read_bound hc.1 ((enorm_integral_le_lintegral_enorm _).trans ?_)
    simpa only [Measure.restrict_univ,Nat.cast_one,eLpNorm_one_eq_lintegral_enorm] using hc.close
  rw [he,Cubic.avg,show (∫ z, ((h.records s₀ X (j+1) τ₀ 0 0).value -
      (h.records s₀ X j τ₀ 0 0).value) z ∂law₀) = _ from
      integral_sub (ha _ hj (g.grid.arc_left _)) (ha _ hj.le (g.grid.arc_right _))] at hu
  exact hu

include hw in
theorem massAdjust_jump (hj : j < g.grid.k) (s₀ : ℝ) (X : Bloc)
    {Y : ℝ} (hc : Major (Seed.product P) Set.univ 1
      (fun z => ‖(h.jumpInsertion j (forward s₀ x.2.1 X) 0 0).value z‖) Y) :
    ‖h.massAdjust s₀ X L (j+1) τ₀ - h.massAdjust s₀ X L j τ₀‖ ≤
      2*g.grid.t (j+1)*Y*‖L‖ := by
  rw [massAdjust,massAdjust,← sub_smul,← Complex.sub_re,_root_.norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans ?_) (norm_nonneg _)
  rw [Cubic.Feed.mark,Cubic.Feed.mark,← mul_sub,norm_mul,← jump_clock hj]
  exact mul_le_mul (Cubic.Feed.factor_norm _ _) (h.mass_jump_value hw hj s₀ X hc)
    (norm_nonneg _) (mul_nonneg zero_le_two (Alarm.Mass.pos _).le)

end Room
end Gauge
end Critical.Shield.Method.Vary
