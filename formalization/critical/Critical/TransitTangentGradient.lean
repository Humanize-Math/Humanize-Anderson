import Critical.TransitTangentEnergy
import Critical.TransitTangentSplit
import Critical.TransitTangentSites
import Critical.MeterTerminalPoints

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentGradientInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent
namespace Shot
variable (p : s.Shot y) (h : s.Room w) {σ : ℝ} {f : Fourier → ℝ}
local notation "c₀" => h.contact p.bound p.arc

def testDrift (σ : ℝ) (f : Fourier → ℝ) (v : Input) (z : ℕ → Ω) :=
  fderiv ℝ f (Lens.image ((c₀).d.atDamping σ z))
    (Lens.image (Lens.drift (c₀) z v.2.1 (Lens.heatJet (-y) h.cube v.2.1) σ))

def testGradient (σ : ℝ) (f : Fourier → ℝ) (z : ℕ → Ω) : Operator →L[ℝ] ℝ :=
  (fderiv ℝ (Lens.scalar σ f) (Lens.triple (c₀) z)).comp
    ((0 : Operator →L[ℝ] Operator).prod
      ((0 : Operator →L[ℝ] Operator).prod (ContinuousLinearMap.id ℝ Operator)))

def testPrice (σ : ℝ) := ‖Lens.image‖ * (16*(σ⁻¹)^2)

theorem testPrice_nonneg (σ : ℝ) : 0 ≤ testPrice σ := by
  unfold testPrice
  positivity

theorem test_pair (v : Input) (D U : (ℕ → Ω) → Operator) (z : ℕ → Ω) :
    p.responseJet σ f h v D z + p.testGradient h σ f z (U z) =
    p.responseJet σ f h v (D+U) z := by
  unfold responseJet
  change _ + fderiv ℝ (Lens.scalar σ f) (Lens.triple (c₀) z) (0,0,U z) = _
  rw [← map_add]
  simp only [Room.trend,Prod.mk_add_mk,add_zero,Pi.add_apply]

theorem test_marked_square (hs : 0 < σ) (hf : Controlled Z f)
    (v : Input) (D : (ℕ → Ω) → Operator) (z : ℕ → Ω) :
    (c₀).S^6 * (p.responseJet σ f h v D z - p.testDrift h σ f v z)^2 ≤
      p.square h v D z * testPrice σ^2 := by
  rw [responseJet,Room.trend,Lens.scalar_split _ _ _ _ _ hs hf,testDrift,add_sub_cancel_right]
  let T := p.terminal h v D z
  have he : 0 ≤ energy (warm_pos (c₀).positive) T :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hh := Lens.scalar_cost hf (Lens.image ((c₀).d.atDamping σ z))
    (Lens.marked (c₀) z v.2.1 (D z) σ)
  have hm := Lens.weighted (c₀) z hs T
  have h₁ : ‖Lens.marked (c₀) z v.2.1 (D z) σ‖ ≤
      (16*(σ⁻¹)^2)*Real.sqrt (energy (warm_pos (c₀).positive) T) := by
    rw [Lens.marked_eq]; exact hm
  have hl := pow_le_pow_left₀ (abs_nonneg _)
    (hh.trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg Lens.image))) 2
  rw [sq_abs,← mul_assoc,mul_pow,Real.sq_sqrt he,mul_comm _ (energy _ _)] at hl
  rw [square,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end Shot
end Gauge
end Critical.Shield.Method.Vary
