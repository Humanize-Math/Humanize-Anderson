import Critical.AnnulusFreeGradientSixteenth
import Critical.AnnulusFreeGradientInterpolate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientFreeBlendFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}

variable {v : V}

/-- The additional exponential weight is attached to the individual columns.
The difference itself only needs an unweighted Hilbert estimate. -/
theorem blend_ae (hk : 0 ≤ κ) (hr : 0 < r) (ht : 0 < T) {c : ℝ} (hc : 0 ≤ c)
    (u v : V) (x : UnitTorus) :
    ∀ᵐ y ∂ν, ‖weightedColumn (2*(4*(κ/8))) r x ((c:ℂ) • (u-v)) y‖^8 ≤
      c^8 * (T^6*‖(u-v) y‖^2 + (2^16/T^8) *
        (‖weightedColumn (2*(4*κ)) r x u y‖^16 + ‖weightedColumn (2*(4*κ)) r x v y‖^16)) := by
  filter_upwards [torusMultiplication_coe (Spatial.Fourth.radial (2*(4*(κ/8))) r x) ((c:ℂ) • (u-v)),
    torusMultiplication_coe (Spatial.Fourth.radial (2*(4*κ)) r x) u,
    torusMultiplication_coe (Spatial.Fourth.radial (2*(4*κ)) r x) v,
    Lp.coeFn_smul (c:ℂ) (u-v),Lp.coeFn_sub u v] with y h h₁ h₂ hs hd
  unfold weightedColumn
  rw [h,h₁,h₂,hs,hd]
  simp only [Spatial.Fourth.radial,ContinuousMap.coe_mk,Pi.smul_apply,hd,Pi.sub_apply,norm_mul,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg hc,Real.norm_of_nonneg (Real.exp_pos _).le]
  let a := Real.exp (3*(2*(4*(κ/8)))*(dist y x/r))
  let b := Real.exp (3*(2*(4*κ))*(dist y x/r))
  have ha : 1 ≤ a := Real.one_le_exp (by positivity)
  have hb : a^2 ≤ b := by
    unfold a b
    rw [sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_nonneg hk (div_nonneg (dist_nonneg (x:=y) (y:=x)) hr.le)]
  have he : b*‖u y-v y‖ ≤ b*‖u y‖+b*‖v y‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
  change (a*(c*‖u y-v y‖))^8 ≤ _
  rw [mul_left_comm a c,mul_pow]
  exact mul_le_mul_of_nonneg_left (blend_values ha hb (norm_nonneg _) he ht) (by positivity)

end Gauge.Room
end Critical.Shield.Method.Vary
