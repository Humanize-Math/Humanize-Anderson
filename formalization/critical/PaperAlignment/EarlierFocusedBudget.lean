import PaperAlignment.EarlierDriftPrice

/-! Absorb the larger one-sample control radius and the moved center of the paired input. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedBudgetUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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





def focusHeight (g : EarlierDrift) (A : ℝ) (n : ℕ) :=
  Real.exp (2*g.κ)*A^12*(radialCost g.hκ*A^(n*2*5+127+n))

def focusVariation (g : EarlierDrift) (A : ℝ) (n : ℕ) :=
  radialCost (half_pos g.hκ)*A^(n*2*5+127+n)

variable {Γ : Type} [MeasurableSpace Γ] {μ : Measure Γ} {V : Γ → ℝ}
    {a p σ H U E : ℝ}

theorem earlier_focus_height (g : EarlierDrift)
    (ha : 1 ≤ a) (hr : 0 < r) (hp : 0 ≤ p) (hh : 0 ≤ H) (hσ : 0 < σ)
    (hB : p*(2*a^25+5)^4 * (2*(a^2*(a^2*r)))^4 ≤ a^(n*2*5+127))
    (h : Bound μ 128 V (radialCost g.hκ*(a^3*r)^4*(a^n*H/σ))) :
    Bound μ 128 (fun z => σ*(p*(Real.exp (2*g.κ)*V z))) (focusHeight g a n*H) := by
  have ha' := zero_lt_one.trans_le ha
  have hj := radialCost_nn g.hκ
  have hs := earlier_panel_charged (B:=0) ha hr hp hj hh hσ hB
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ σ*p),Real.exp_zero,one_mul,mul_one] at hs
  simp_rw [←mul_assoc σ,←mul_assoc (σ*p)]
  refine (h.scale (σ*p*Real.exp (2*g.κ))).mono ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ σ*p*Real.exp (2*g.κ))]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ Real.exp (2*g.κ)*a^12)).trans_eq ?_)
  · ring
  · unfold focusHeight
    ring

theorem earlier_focus_variation (g : EarlierDrift)
    (ha : 1 ≤ a) (hr : 0 < r) (hp : 0 ≤ p) (hh : 0 ≤ H) (hσ : 0 < σ)
    (hU : 0 ≤ U) (hE : Real.exp (-(g.κ/48*(U/r))) ≤ E)
    (hB : p*(2*a^25+5)^4 * (2*(a^2*(a^2*r)))^4 ≤ a^(n*2*5+127))
    (h : Bound μ 128 V (radialCost (half_pos g.hκ)*r^4*
      (Real.exp (-(g.κ/6*(U/r)))*(2*(a^n*H)/σ)))) :
    Bound μ 128 (fun z => σ*(p*(Real.exp (2*g.κ*(U/480/r))*V z/E)))
      (focusVariation g a n*(2*H)) := by
  have ha' := zero_lt_one.trans_le ha
  have hj := radialCost_nn (half_pos g.hκ)
  have he := (Real.exp_pos _).trans_le hE
  have hc : Real.exp (2*g.κ*(U/480/r))/E*Real.exp (-(g.κ/6*(U/r))) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ he,one_mul,←Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) hE
    have hg := mul_nonneg g.hκ.le (div_nonneg hU hr.le)
    rw [show U/480/r = U/r/480 by ring]
    linarith only [hg]
  have hs := earlier_panel_charged (B:=0) ha hr hp hj (by positivity : 0 ≤ 2*H) hσ hB
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ σ*p),Real.exp_zero,one_mul,mul_one] at hs
  simp_rw [show ∀ z, σ*(p*(Real.exp (2*g.κ*(U/480/r))*V z/E)) =
      (σ*p*(Real.exp (2*g.κ*(U/480/r))/E))*V z by intro z;ring]
  refine (h.scale (σ*p*(Real.exp (2*g.κ*(U/480/r))/E))).mono ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ σ*p*(Real.exp (2*g.κ*(U/480/r))/E))]
  refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (by positivity : 0 ≤ σ*p*(radialCost (half_pos g.hκ)*r^4*(a^n*(2*H)/σ))) hc).trans hs)
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary