import PaperAlignment.CommonPhiInitialSize
import PaperAlignment.CommonPhiInitialScalar

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiInitialArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix Lifts Tangent.Radii
open scoped ContinuousMap
namespace AnchorSite
variable {i : Cutoff} (p : AnchorSite a i x Gₐ) {θ : ℝ} (fit : Fit n n θ) (hβ : β ≤ 1/100)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "ρ₀" => p.interior.phiPlane p.lower p.upper p.matrix

variable {A Cₘ x₀ : ℝ} {M' : KineticMatrix} {c : ℝ}
  (u : AnchorSite a i (center i c M') Gₐ)
  (hs : Delayed.Site a A x₀ Cₘ i c Gₐ M')
local notation "η₀" => u.interior.phiPlane u.lower u.upper u.matrix


open PhiPlane Micro

include u in
theorem initial_amplitude (hB : 1 ≤ B) (v : a.grid.arc 0) :
    time (-v.val)*|c-1| ≤ 1 := by
  have hu : time (-v.val) ≤ (1+10*q.setup.δ/2)*a.grid.t 0 :=
    (a.grid.onArc (Nat.zero_le _) v.property).after
  rw [a.grid.start] at hu
  change time (-v.val) ≤ (1+10*q.setup.δ/2)*a.startTime at hu
  have he : a.startTime*|c-1| ≤ 1/8 := by
    refine le_trans (b:=a.startTime*(|(center i c M').1-1| + B*Real.exp (2*i.length))) ?_
      u.interior.allowed.clip
    have hh : 0 ≤ B := zero_le_one.trans hB
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) a.startTime_pos.le
  refine (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  have hg := q.setup.pos
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (by linarith only [q.setup.small])

theorem initial_arc (hB : 1 ≤ B) (v : a.grid.arc 0) {D : ℝ} (hC : 0 ≤ Cₘ)
    (hg : ∀ l k, M' l k = M' k l)
    (hd : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2)
    (hm : |c-1| ≤ Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2) :
    |(η₀).capValue (Nat.zero_le _) v| ≤
      (Cₘ+(D^2+Cₘ)/(10*q.setup.δ))*(coupling i.strength i.ε)^2 := by
  have hh := (η₀).cap_linear (Nat.zero_le _) v
  dsimp only at hh
  rw [price_zero u] at hh
  exact initial_scalar (time_pos _) (mul_pos (by norm_num) q.setup.pos) i.positive
    (sq_nonneg _) hC (u.initial_radius hB v) hm (u.initial_amplitude hB v)
    (u.size_initial hg hd) hh

end AnchorSite
end Critical.Shield.Prescribed
