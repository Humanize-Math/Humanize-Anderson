import Critical.AnnulusFreeGradientScaled
import Critical.AnnulusPointBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientFreeDimensionsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {g Z G Y : ℝ}

def columnAllowance (s : Setup β) (hk : 0 < κ) (C G Z : ℝ) :=
  4 * scaledColumnPrice s (mul_pos (by norm_num : (0:ℝ) < 4) hk) C
    (Real.exp (4*κ)) (s.M*G) * Z

theorem dimension_fee (S : Setup β) (hk : 0 < κ) (hr : 0 < r)
    (hu : r ≤ 1/2) (ha : a.S = r^2) (hZ : 0 ≤ Z) (hg : 0 ≤ g)
    (hC : 0 ≤ C) (hY : 0 ≤ Y) (hp : columnAllowance S hk C G Z ≤ Y) :
    let hk' := mul_pos (by norm_num : (0:ℝ) < 4) hk
    (a.base^2)⁻¹ *
      packageCost S hk' r C (smoothingMoment (4*κ) r Z) (baseMoment hk' r Z)
        (Real.exp (4*κ)*|g|) (S.M*(g*G)) ≤ g*Y/r^6 := by
  intro hk'
  have hu' : a.S ≤ 1 := ha.trans_le (by nlinarith only [hu,hr])
  have hs : r^2 ≤ 2*a.base := ha.ge.trans (Tangent.Reading.base_lower a hu')
  have hs' : r^4 ≤ 4*a.base^2 := by
    refine le_trans (le_of_eq (show r^4 = (r^2)^2 by ring))
      ((pow_le_pow_left₀ (sq_nonneg _) hs 2).trans_eq ?_)
    ring
  have ha' := a.base_pos
  rw [scaled_column_fee S hk' hr hZ hC,abs_of_nonneg hg]
  have he : scaledColumnPrice S hk' C (Real.exp (4*κ)*g) (S.M*(g*G)) * Z ≤
      g*Y/4 := by
    have hh := mul_le_mul_of_nonneg_left hp hg
    unfold columnAllowance scaledColumnPrice at *
    linarith only [hh]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (sq_nonneg _))
    (by positivity : 0 ≤ (a.base^2)⁻¹)).trans ?_
  have h : r^6 ≤ a.base^2*(4*r^2) := by
    linarith only [mul_le_mul_of_nonneg_right hs' (sq_nonneg r)]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (mul_nonneg hg hY) (by positivity) h)
  field_simp

end Gauge.Room
end Critical.Shield.Method.Vary
