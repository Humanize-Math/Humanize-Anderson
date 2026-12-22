import PaperAlignment.EarlierPanelBudget
import PaperAlignment.EarlierDriftResidual

/-! Absorb all the powers of small radii from the old value and the paired difference. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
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
variable {θ C : ℝ} {i j k l n f p : ℕ} {d : Board s w N θ M}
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


variable {K₂ Z y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


variable {X : TangentV} {r κ : ℝ}
local notation "σ₀" => scaling w A (r₀) X




def driftHeight (g : EarlierDrift) (A : ℝ) (n : ℕ) (u : ℝ) :=
  radialCost g.hκ*A^(n*2*5+127+n)*Real.exp (-(g.α*u))

def driftDifference (g : EarlierDrift) (A : ℝ) (n : ℕ) (u : ℝ) :=
  radialCost (half_pos g.hκ)*A^(n*2*5+127+n)*Real.exp (-(g.κ/6*u))

private theorem drift_absorb {Γ : Type} [MeasurableSpace Γ] {μ : Measure Γ} {V : Γ → ℝ}
    {a p σ J r H B : ℝ} (ha : 1 ≤ a) (hr : 0 < r) (hp : 0 ≤ p) (hJ : 0 ≤ J)
    (hh : 0 ≤ H) (hσ : 0 < σ)
    (hB : p*(2*a^25+5)^4 * (2*(a^2*(a^2*r)))^4 ≤ a^(n*2*5+127))
    (h : Bound μ 128 V (J*r^4*(Real.exp B*(a^n*H/σ)))) :
    Bound μ 128 (fun z => σ*(p*V z)) (J*a^(n*2*5+127+n)*Real.exp B*H) := by
  simp_rw [←mul_assoc σ]
  exact (h.scale (σ*p)).mono (earlier_panel_charged ha hr hp hJ hh hσ hB)

theorem earlier_drift_prices {Γ : Type} [MeasurableSpace Γ] {μ : Measure Γ} {V U : Γ → ℝ}
    {a p σ r H u : ℝ} (g : EarlierDrift) (ha : 1 ≤ a) (hr : 0 < r) (hp : 0 ≤ p)
    (hh : 0 ≤ H) (hσ : 0 < σ)
    (hB : p*(2*a^25+5)^4 * (2*(a^2*(a^2*r)))^4 ≤ a^(n*2*5+127))
    (h : Bound μ 128 V (radialCost g.hκ*r^4*(a^n*H/σ)))
    (h' : Bound μ 128 U (radialCost (half_pos g.hκ)*r^4*
      (Real.exp (-(g.κ/6*u))*(2*(a^n*H)/σ)))) :
    Bound μ 128 (fun z => σ*(p*(V z*Real.exp (-(g.α*u))))) (driftHeight g a n u*H) ∧
    Bound μ 128 (fun z => σ*(p*U z)) (driftDifference g a n u*(2*H)) := by
  have he := h.scale (Real.exp (-(g.α*u)))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,mul_left_comm] at he
  simp only [smul_eq_mul] at he
  constructor
  · simp_rw [mul_comm (V _) (Real.exp _)]
    exact drift_absorb ha hr hp (radialCost_nn _) hh hσ hB he
  rw [mul_left_comm 2 (a^n) H] at h'
  exact drift_absorb ha hr hp (radialCost_nn _) (by positivity) hσ hB h'

end Board
end Gauge
end Critical.Shield.Method.Vary