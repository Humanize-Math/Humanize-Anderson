import Critical.TransitEndTrack
import Critical.TransitEndBlock

/-! No neighborhood estimate is required in the shooting problem.
The scale discount is supplied by the actual solution of its linear system. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndControlFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}




namespace Gauge
open RealAxis (Controlled)

/-- Exactly one terminal time, the last point used by the shooting
iteration. No translated copy at a later time is required. -/
def EndControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C α : ℝ) : Prop :=
  ∀ {n : ℕ} {A a : ℝ} {w : Input} {s : Gauge W φ m B A} {X : Tangent.Match.Velocity MatrixData}
    {p : s.Shot (-Critical.Budget.a*A)} {k : ℕ} {e : Bounds}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (b : EndBlock p hw.self_of_nhds a),
    let v := reverseVelocity a w.2.1.2.1 X
    let D := (b.close k e).D k X
    ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
    X.1 = 1 → ‖direction v‖ ≤ Real.exp (8*A) → p.FixedTransport hw.self_of_nhds (b.U X) →
    0 ≤ D ∧ D ≤ 4*(1+C)*Real.exp ((-A/2 + Critical.Budget.a*A)/4) →
    ∀ᶠ u in 𝓝[stateBox n] w, EndDirections W φ m B J R N C α n u v

theorem end_control (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R C α : ℝ)
    (hb : β ≤ 1/100000000) (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2))
    (hC : 1 ≤ C) (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a) :
    ∀ᶠ N in atTop, Covered W φ m B J R N → EndControl W φ m B J R N C α := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (point_still W φ m B hb)
  filter_upwards [end_near W φ m J R hb hc, eventually_ge_atTop T,
    eventually_ge_atTop (Shot.transportStart β)] with N hnear hn hs hcov
  intro n A a w s X p k e hw b v D h₀ he ha hx hv hU hD
  have hA := (le_max_left N (n:ℝ)).trans ha.ge
  have hm : 10*max α 0 ≤ Critical.Budget.tau Critical.Budget.a := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10)]
    exact max_le hα (by norm_num [Critical.Budget.tau,Critical.Budget.a])
  refine hnear hcov h₀ he ha hw hC hα hv ?_
  intro p' h hbad f hf
  have ep : p' = p := Subsingleton.elim _ _
  subst p'
  have eh : h = hw.self_of_nhds := Subsingleton.elim _ _
  subst h
  have hu : -A ≤ -Critical.Budget.a*A := by unfold Critical.Budget.a; linarith only [s.pos]
  obtain ⟨d,hd⟩ := hU.fixed (hs.trans hA) hu (le_refl A)
  have he' : A ≤ 2*A := by linarith only [s.pos]
  exact hT A (hn.trans hA) p hw.self_of_nhds hC hm le_rfl he' ⟨le_rfl,he'⟩
    hw hv hbad hD.1 hD.2 (b.points k e hw hx) d hf (hd hf)

end Gauge
end Critical.Shield.Method.Vary
