import PaperAlignment.EarlierStripPair

/-! The scaled deterministic envelope has a polynomial integral, with no free inverse power of the physical radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripScaleUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4200000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open scoped ContinuousMap
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local instance earlierStripScaleVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

variable {L w b δ σ : ℝ} {p : PT}

variable {a u : ℝ} {K₁ : PT → ℂ}
theorem StripKernel.raise (h : StripKernel p r κ D K₁) (hD : D ≤ M) :
    StripKernel p r κ M K₁ :=
  ⟨h.1,fun v => (h.2 v).trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)⟩

theorem strip_scaled {n : ℕ} {A : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (ha : a = r^2) (hb : 0 < b)
    (hp : u ≤ b^2) (hh : a/b ≤ A^n) :
    (a^3*u)/b^3*(D/b*(L*A^3/b^2))^2 ≤
      ((D*L)^2 * A^(n*7+6))/r^8 := by
  have ht : 0 ≤ a := (sq_nonneg _).trans_eq ha.symm
  have he : 0 ≤ a/b := by positivity
  rw [le_div_iff₀ (by positivity : 0 < r^8)]
  calc
    _ ≤ (a^3*b^2)/b^3*(D/b*(L*A^3/b^2))^2*r^8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (pow_nonneg ht _)) (by positivity)) (sq_nonneg _)) (by positivity)
    _ = (D*L)^2*((a/b)^7*A^6) := by rw [ha];field_simp;ring
    _ ≤ _ := by
      rw [pow_add A (n*7) 6,pow_mul A n 7]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hh 7)
        (by positivity)) (sq_nonneg _)

theorem strip_mass (hD : 0 ≤ D) (hr : 0 < r) (hk : 0 < κ) (p : PT) :
    (∫ u, stripEnvelope p r κ (D/r^8) u ∂ν₂) ≤
      D * (radialCost (show 0 < κ/4 by positivity))^2 := by
  refine (strip_envelope_mass (by positivity : 0 ≤ D/r^8) hr hk p).trans_eq ?_
  field_simp
  ring

theorem StripKernel.strip_price (h : StripKernel p r κ (D/r^8) K₁)
    (hD : 0 ≤ D) (hr : 0 < r) (hk : 0 < κ) :
    PriceKernel p r κ (D * (radialCost (show 0 < κ/4 by positivity))^2) K₁ := by
  refine (h.price (by positivity) hr hk).raise (le_of_eq ?_)
  field_simp
  ring

end Gauge.Board
end Critical.Shield.Method.Vary
end
