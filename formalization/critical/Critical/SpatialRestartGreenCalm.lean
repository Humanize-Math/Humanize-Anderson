import Critical.SpatialRestartGreenRows

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenCalmFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

open Tangent.Even
variable {μ : Measure Y} [IsFiniteMeasure μ] {V : Y → Op}
variable {B : ℝ} (q : Scheme β B)

def bill (R P E H T : ℝ) :=
  R^3 * q.L^2 * (2*Real.sqrt (2*(4*R*(3*P)))*(radialCost (half_pos q.positive) * R^2*H) +
    3*E*T)

theorem drift_on {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : a.a = matrixHeat G hG) (he : a.b.ref.D = b.b.ref.D)
    (h : a.a = b.a) (hs : Alarm.Thermal.Slender (-a.s)) (hl : 4*b.S ≤ a.S)
    (hz : ∀ z, Decay.Prepared (a.b.V z) (Real.exp (-a.s)) B)
    (p : PT) {P E F T : ℝ} (hP : 0 ≤ P) (hE : E ≤ 1) (hE₀ : 0 ≤ E)
    (hm : AEStronglyMeasurable V μ)
    (hme : AEStronglyMeasurable (fun z => Reading.drift a b z (V z) p) μ)
    (hT : Bound μ 128 (fun z => b.S*‖V z‖) T)
    (hf : ∀ u : PT, Bound μ 128 (fun z => Reading.report b.positive (V z) u) F)
    (hq : ∀ᵐ z ∂μ, ∀ x ∈ ({p.1,p.2} : Set UnitTorus), Small a b z x (Real.exp (-a.s)) q.κ q.L P E) :
    Bound μ 128 (fun z => Reading.drift a b z (V z) p) (bill q (a.S/b.S) P E F T) := by
  let R := a.S/b.S
  have ht := heated_bound b p (Real.exp_pos _) hs.1 q.positive hm (hf p).pos hf
  let D := 2*Real.sqrt (2*(4*R*(3*P)))
  have hb : 0 ≤ D := by unfold D; positivity
  have hr : 0 < R := div_pos a.positive b.positive
  have htotal := (ht.scale D).add (hT.scale (3*E)) (by decide)
  have hc := htotal.scale (R^3*q.L^2)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R^3*q.L^2), Real.norm_of_nonneg hb,
    Real.norm_of_nonneg (by positivity : 0 ≤ 3*E)] at hc
  change Bound μ 128 _ (R^3*q.L^2 *
    (D*(radialCost (half_pos q.positive) * R^2*F) + 3*E*T))
  refine hc.major hme ?_
  filter_upwards [hq] with z hq
  have h₀ := q.drift_bound hG ha he h hs hl z (hz z) (V z) p hP hE hE₀ hq
  rw [mul_div_assoc 4] at h₀
  exact h₀.trans (Real.le_norm_self _)

end Critical.Shield.Method.Vary.Gauge.Board.Green
