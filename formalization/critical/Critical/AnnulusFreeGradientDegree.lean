import Critical.AnnulusFreeGradientPolynomial
import Critical.AnnulusFreeGradientBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradDegreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Shot

def gradientPower (θ : ℝ) (J : ℕ) := θ/8/512/(J+3:ℕ)
def probeMoment (N θ : ℝ) (J : ℕ) := N ^ gradientPower θ J

theorem depth_power (hn : 0 ≤ N) (θ : ℝ) (J : ℕ) :
    (probeMoment N θ J)^(J+3) = Board.gradientSize N θ := by
  unfold probeMoment gradientPower Board.gradientSize localCap
  rw [←Real.rpow_mul_natCast hn,div_mul_cancel₀ _ (by positivity : ((J+3:ℕ):ℝ) ≠ 0)]

theorem charge_power (m : Method q.setup) (hk : 0 < κ) (C : ℝ) (J : ℕ)
    {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1) (a : ℝ) :
    ∀ᶠ N in atTop, let Z := probeMoment N θ J
    1 ≤ Z ∧ Z ≤ N ∧ entryCharge m hk C Z J ≤ N ∧
    ∀ A g : ℝ, N ≤ A → 1 ≤ g*A →
      entryCharge m hk C Z J *
        (entrancePrice m hk Z A g * aperture m a) ≤ g*Board.gradientSize N θ := by
  let c := entryCharge m hk C 1 J
  let r := immediate m hk * aperture m a
  have hc : 0 ≤ c := entryCharge_nn m hk zero_le_one _ _
  have hz : Tendsto (fun n => probeMoment n θ J) atTop atTop :=
    tendsto_rpow_atTop (by unfold gradientPower; positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),hz.eventually (eventually_ge_atTop 1),
    hz.eventually (eventually_ge_atTop c),hz.eventually (eventually_ge_atTop (c*r))]
    with N hn hl hb hr
  let Z := probeMoment N θ J
  have hZ : 1 ≤ Z := hl
  have hh : Z^(J+3) ≤ N := by
    rw [depth_power (zero_le_one.trans hn)]
    exact (Real.rpow_le_rpow_of_exponent_le hn
      (by linarith only [hu] : θ/8/512 ≤ 1)).trans_eq (Real.rpow_one _)
  have he : entryCharge m hk C Z J ≤ c * Z^(J+1) := entry_factor m hk C J hl
  refine ⟨hl,(le_self_pow₀ hZ (by omega : J+3 ≠ 0)).trans hh,?_,?_⟩
  · refine (he.trans (mul_le_mul_of_nonneg_right hb (by positivity))).trans ?_
    rw [←pow_succ']
    exact (pow_le_pow_right₀ hl (by omega : J+1+1 ≤ J+3)).trans hh
  intro A g ha hg
  have hg' := nonneg_of_mul_nonneg_left (zero_le_one.trans hg)
    (zero_lt_one.trans_le (hn.trans ha))
  have hi := entrancePrice_nn m hk (zero_le_one.trans hZ) A g
  have hp := aperture_pos m a
  refine (mul_le_mul he (mul_le_mul_of_nonneg_right
    (entrance_factor m hk (hn.trans ha) hg hZ) hp.le)
    (mul_nonneg hi hp.le) (by positivity)).trans ?_
  calc
    _ = c*r*(g*Z^(J+2)) := by unfold r; ring
    _ ≤ Z*(g*Z^(J+2)) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by rw [←depth_power (zero_le_one.trans hn)]; unfold Z; ring

end Room
end Gauge
end Critical.Shield.Method.Vary
