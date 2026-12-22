import Critical.TransitArcShapeMean
import Critical.TangentStartTape
import Critical.TransitArcClockAngular

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShapePointInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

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


open Meter.Trace.Growth
local notation "τ" => RealAxis.HeatSymbol.time

def ShapeAllowance (β A : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : KineticMatrix} (hG : matrixCube G (1/8)) {d : Modes.Sample Ω}
    {t : ℝ} {a : Coordinates.Kinetic}, d.ref.D = (matrixKinetic G hG).D →
    (∀ z, Decay.Prepared (d.V z) (Real.sqrt t) heatCost) →
    Meter.Safe d t a (t/(β/2)) → t ≤ 1 → 2*Real.pi*Real.sqrt t ≤ 1 →
    ∀ u ∈ Icc (0:ℝ) 1, ∀ i j,
      |Meter.cosine (Meter.mean μ (Meter.energy d t a u)) i j| ≤ ‖a‖*A

theorem shape_allowance (hb : 0 < β) : ∃ A : ℝ, 0 ≤ A ∧ ShapeAllowance β A := by
  obtain ⟨C,κ,hC,hκ,h⟩ := Meter.replay_rapid (half_pos hb)
    (show 0 ≤ heatCost by unfold heatCost; positivity)
  let A := Meter.shapePrice (C*Real.exp (8*κ)*Outer.Modulation.shellFactor κ)
  refine ⟨|A|,abs_nonneg _,?_⟩
  intro Ω _ μ _ G hG d t a hD hv hs ht hπ u hu i j
  have hw := hs.origin.positive
  refine le_trans (hs.shape_mean ht hu hC hκ ?_ i j) (mul_le_mul_of_nonneg_left
    (le_abs_self A) (norm_nonneg _))
  intro z
  exact h (Real.sqrt_pos.mpr hw) (Real.sqrt_le_one.mpr ht) hπ
    (Real.sq_sqrt hw.le).symm.le hG z hD (fun {_ _} hf => hv z hf) (hs _ hu)

theorem shape_frequency (hy : y ≤ -β*scale j) (hs : 2*Real.pi ≤ β*scale j) :
    2*Real.pi*Real.sqrt (τ (-y)) ≤ 1 := by
  rw [RealAxis.HeatSymbol.time,neg_neg,Real.sqrt_sq (Real.exp_pos _).le,
    ← neg_neg y,Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_one (Real.exp_pos _)).mpr
  exact le_trans (by linarith only [hy,hs]) (Real.add_one_le_exp _)

end Gauge
end Critical.Shield.Method.Vary
