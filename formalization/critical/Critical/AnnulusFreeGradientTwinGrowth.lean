import Critical.AnnulusFreeGradientTwinTotal
import Critical.AnnulusFreeGradientTwinCoeff
import Critical.AnnulusFreeGradientDegree
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinGrowthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator



open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {h} {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}


open Spatial.Fourth Tangent.FreeSum
variable {κ Z c H b D₁ : ℝ} {S : Set UnitTorus}


open Tangent.Cylindrical.Channel Tangent.Cylindrical.Local
variable {n k : ℕ}



private theorem pair_quadratic {a b d X Y : ℝ} (hz : 1 ≤ Z) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (he : X ≤ Y*Z^2) :
    a*(b*X)+d ≤ (a*(b*Y)+d)*Z^2 := by
  rw [add_mul,mul_assoc a, mul_assoc b]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hb) ha)
    (le_mul_of_one_le_right hd (one_le_pow₀ hz))

theorem first_price_factor (hk : 0 < κ) (H : ℝ) (hz : 1 ≤ Z)
    (hg : 0 ≤ G) (hl : 0 ≤ L) :
    firstPrice G L hk H Z ≤ firstPrice G L hk H 1 * Z^2 := by
  have hh : 0 ≤ pairedGain G L := by unfold pairedGain;positivity
  have hj := jitter_control.choose_spec.1
  have he := pair_quadratic hz (mul_nonneg hh (Real.sqrt_nonneg (decayVolume hk)))
    (Real.exp_pos κ).le (show 0 ≤ pairedGain G L + G*L*jitter_control.choose*2 by positivity)
    (seed_pair_factor hk H hz)
  unfold firstPrice
  convert he using 1 <;> ring

theorem past_price_factor (q : Plan β) (hk : 0 < κ) (D₁ H : ℝ) (hz : 1 ≤ Z)
    (hg : 0 ≤ G) (hl : 0 ≤ L) :
    pastPrice q G L hk D₁ H Z ≤ pastPrice q G L hk D₁ H 1 * Z^2 := by
  have hh : 0 ≤ pairedGain G L := by unfold pairedGain;positivity
  have hi := halfScaleBound_pos q
  have he := pair_quadratic hz
    (show 0 ≤ pairedGain G L * Real.sqrt (decayVolume hk) * (halfScaleBound q+1)
      by positivity) (Real.exp_pos κ).le hh (layer_pair_factor hk D₁ H hz)
  have he' := mul_le_mul_of_nonneg_right he q.setup.nonneg
  unfold pastPrice pastRate
  convert he' using 1 <;> ring

theorem twin_prices (q : Plan β) (hk : 0 < κ) (D₁ H : ℝ) (hg : 0 ≤ G)
    (hl : 0 ≤ L) (n : ℕ) {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ N in atTop, let Z := probeMoment N θ n
      1 ≤ Z ∧ firstPrice G L hk H Z + pastPrice q G L hk D₁ H Z * N ≤ N^2 := by
  let a := firstPrice G L hk H 1
  let b := pastPrice q G L hk D₁ H 1
  have hz : Tendsto (fun n' => probeMoment n' θ n) atTop atTop :=
    tendsto_rpow_atTop (by unfold gradientPower; positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),hz.eventually (eventually_ge_atTop 1),
    hz.eventually (eventually_ge_atTop (|a|+b))] with N hn hz he Z
  have hZ : 1 ≤ Z := hz
  have hh : Z^(n+3) ≤ N := by
    rw [depth_power (zero_le_one.trans hn)]
    exact (Real.rpow_le_rpow_of_exponent_le hn
      (by linarith only [hu] : θ/8/512 ≤ 1)).trans_eq (Real.rpow_one _)
  have hN := zero_le_one.trans hn
  refine ⟨hZ,(add_le_add (first_price_factor hk H hZ hg hl)
    (mul_le_mul_of_nonneg_right (past_price_factor q hk D₁ H hZ hg hl) hN)).trans ?_⟩
  have h₀ : a ≤ |a| * N := (le_abs_self a).trans (le_mul_of_one_le_right (abs_nonneg _) hn)
  calc
    _ ≤ |a| * N*Z^2 + b*Z^2*N := add_le_add (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)) le_rfl
    _ = (|a|+b)*(Z^2*N) := by ring
    _ ≤ Z*(Z^2*N) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = Z^3*N := by ring
    _ ≤ N^2 := by
      rw [sq N]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ hZ (by omega : 3 ≤ n+3)).trans hh) hN

end Room
end Gauge
end Critical.Shield.Method.Vary
