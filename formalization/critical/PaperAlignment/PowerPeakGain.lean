import PaperAlignment.PowerSigmaCross
import Critical.SpatialTotalKernelGauge

noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
variable [HeatRatio]
open Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

open private exp_diff from Critical.SpatialKernelShift

def reserve := heatRatio/8
theorem reserve_pos : 0 < reserve := div_pos heatRatio_pos (by norm_num)
def angle (τ : ℝ) := 4*τ*heatRatio
theorem angle_pos (hτ : 0 < τ) : 0 < angle τ := by
  have := heatRatio_pos
  unfold angle
  positivity

def gain (S t τ : ℝ) (k : Grid 4) :=
  Real.exp (-(S*heatRatio)*frequency k+t*reserve*frequency k) -
  Real.exp (-(t*angle τ)*frequency k+t*reserve*frequency k)

theorem gain_le {S : ℝ} (ht : 0 < t)
    (hl : t ≤ 4*S) (hτ : 1/16 ≤ τ) (k : Grid 4) :
    |gain S t τ k| ≤ 8*|S/t-4*τ| := by
  have hf : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh := heatRatio_pos
  have hb : 0 ≤ t*heatRatio*frequency k := by positivity
  let u := t*heatRatio*frequency k/8
  refine le_trans (exp_diff (u := u) ?_ ?_) ?_
  · unfold reserve u
    linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg hh.le hf)]
  · unfold reserve angle u
    linarith only [mul_le_mul_of_nonneg_right hτ hb]
  rw [add_sub_add_right_eq_sub]
  have he : -(S*heatRatio)*frequency k - -(t*angle τ)*frequency k =
      -(S/t-4*τ)*(t*heatRatio*frequency k) := by
    unfold angle
    field_simp
    <;> ring
  rw [he,abs_mul,abs_neg,abs_of_nonneg hb,mul_assoc,mul_comm 8]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he' := Real.add_one_le_exp u
  unfold u at *
  linarith only [he']

theorem gain_limit {S T : ℕ → ℝ} (ht : ∀ n, 0 < T n)
    (hl : ∀ n, T n ≤ 4*S n)
    (hτ : 1/16 ≤ τ) (hσ : Tendsto (fun n => S n/T n) atTop (𝓝 (4*τ))) :
    ∃ D : ℕ → UnitTorusOperator, Tendsto D atTop (𝓝 0) ∧ ∀ n u k,
      (torusOperatorFourierBasis 1).repr (D n u) k =
      (gain (S n) (T n) τ k:ℂ)*(torusOperatorFourierBasis 1).repr u k := by
  let C n := 8*|S n/T n-4*τ|
  have hc n : 0 ≤ C n := by unfold C; positivity
  have hb n k : ‖(gain (S n) (T n) τ k:ℂ)‖ ≤ C n := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact gain_le (ht n) (hl n) hτ k
  refine ⟨fun n => torusFourierMultiplier _ (hc n) (hb n),?_,
    fun _ _ _ => torusFourierMultiplier_repr _ _ _ _ _⟩
  have hz : Tendsto C atTop (𝓝 0) := by
    simpa [C] using ((hσ.sub_const (4*τ)).abs).const_mul 8
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => torusFourierMultiplier_norm_le _ (hc n) (hb n)) hz

end Critical.Shield.Spatial.PulsePeak
end
