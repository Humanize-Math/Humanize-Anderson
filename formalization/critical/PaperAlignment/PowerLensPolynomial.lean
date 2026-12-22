import PaperAlignment.EarlierFocusedGrowth
import PaperAlignment.PowerLensDistance
import PaperAlignment.PowerLensSeed
import PaperAlignment.EarlierStartPrepared
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensPolynomialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)




open Shot Rings
local notation "r" => Real.exp y
local notation "j₀" => s.grid.firstFace y
local notation "H₀" => UnitTorusL2
local notation "a₀" => d.point e
variable {τ u H : ℝ} {hτ : 0 < τ}

theorem lens_polynomial (a : ShortPulseInitial q hτ) (i j : ℕ) :
    JumpPoly fun _ A => lensStartCost a A i j * Real.exp (a.γ / 2 * max 20000000 a.C) := by
  unfold lensStartCost earlierStartPrice bareCost lensStartL
  simp only [div_eq_mul_inv,sq]
  repeat' first | exact JumpPoly.const _ | apply JumpPoly.powA | apply JumpPoly.mul |
    apply JumpPoly.add | apply JumpPoly.norm | apply JumpPoly.sup

theorem lens_polynomial_cost (a : ShortPulseInitial q hτ) (i j : ℕ) :
    ∃ c : ℕ, ∀ᶠ N in atTop, ∀ A ≥ N, ∀ v : ℝ,
      lensStartCost a A i j * lensStartFactor a v ≤ A^c * Real.exp (-(a.γ/2*v)) := by
  obtain ⟨c,hc⟩ := lens_polynomial a i j
  refine ⟨c,?_⟩
  filter_upwards [hc] with N h A hA v
  have hh := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (h A hA))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
  rw [lensStartFactor,mul_assoc,←Real.exp_add]
  ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary
end
