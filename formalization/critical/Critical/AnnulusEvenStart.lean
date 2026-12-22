import Critical.AnnulusEvenBasis
import Critical.OriginTouchMoment

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusEvenStartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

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


open Shot
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "n₀" => (⌊A⌋₊:ℝ)





open Tangent
open Outer.Residual
open scoped ENNReal
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem sample_128 (ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∀ᶠ A in atTop, ∀ i : Cutoff, A/2 ≤ i.length → i.length ≤ A+2 →
      Even.Bound ν₀ 128 (ψ.sample (Seed.copy W 0) i.ε) (Real.exp (6*A)) := by
  obtain ⟨H,hH,hh⟩ := Touch.peak_moment ψ (Seed.copy W 0) (by decide : 0 < 128)
  filter_upwards [eventually_ge_atTop (40000 : ℝ),eventually_ge_atTop (4*(ψ.radius+3)),
    eventually_ge_atTop H] with A hA hR hH'
  intro i h₁ h₂
  have hl : 1 ≤ i.length := by linarith only [hA,h₁]
  have hp := Real.add_one_le_exp i.length
  have he : 16416 ≤ Real.exp i.length := by linarith only [hp,h₁,hA]
  have hi := i.positive
  have hi' : Real.exp i.length = 1/i.ε := Real.exp_log (one_div_pos.mpr hi)
  have hc : i.ε * (2*(ψ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ hi,← hi']
    linarith only [hp,hR,h₁]
  have hs : 0 < Real.sqrt i.length := Real.sqrt_pos.mpr (zero_lt_one.trans_le hl)
  have hg := one_div_pos.mpr hs
  have hv := hh hl he hc hs hg (by rw [one_div,inv_mul_cancel₀ hs.ne'];norm_num)
  have hu : Touch.peak ψ (Seed.copy W 0) i (Real.sqrt i.length) (1/Real.sqrt i.length) =
      fun z => ‖ψ.sample (Seed.copy W 0) i.ε z‖ := by
    funext z
    rw [Touch.peak,←mul_assoc,one_div,mul_inv_cancel₀ hs.ne',one_mul]
  rw [hu,eLpNorm_norm] at hv
  refine ⟨(Real.exp_pos _).le,(ψ.measurable_sample _ _).aestronglyMeasurable,
    hv.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h₃ : Real.sqrt i.length ≤ Real.exp (2*A) := by
    refine (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hl,le_self_pow₀ hl (by decide)⟩).trans ?_
    linarith only [h₂,hA,Real.add_one_le_exp (2*A)]
  have h₄ : H ≤ Real.exp A := by linarith only [hH',Real.add_one_le_exp A]
  rw [show Real.sqrt i.length/i.ε^2 = Real.sqrt i.length*(Real.exp i.length)^2 by
    rw [hi',div_pow,one_pow,mul_one_div]]
  refine (mul_le_mul h₄ (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [h₂,hA]

end Room
end Gauge
end Critical.Shield.Method.Vary
