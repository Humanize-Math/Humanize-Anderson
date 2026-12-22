import Critical.TransitArcFirstPreamble

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcPricesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

theorem first_price (C : ℝ) :
    ∀ᶠ M in atTop, ∀ {A g : ℝ}, |A| ≤ C*Real.exp (2*M) → |g| ≤ 800 →
      Alarm.Mass.price A g M ≤ (1/M)^2/4 := by
  let U := 2*C^2+34*800^2
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) 90
    (by norm_num)).const_mul U
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    eventually_gt_atTop (0:ℝ)] with M hh hm A g hA hg
  have h₁ : A^2*Real.exp (-180*M) ≤ C^2*Real.exp (-90*M) := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) hA 2
    rw [sq_abs,mul_pow, sq (Real.exp _),← Real.exp_add] at hu
    refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hm])) (sq_nonneg _)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at h₂
  have he : Real.exp (90*M)*Real.exp (-180*M) = Real.exp (-(90*M)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (-(90*M))).le
  have h₄ : Alarm.Mass.price A g M ≤ U * Real.exp (-(90*M)) := by
    unfold Alarm.Mass.price U
    rw [add_mul,mul_assoc (2*g^2),he]
    rw [show -90*M = -(90*M) by ring] at h₁
    linarith only [h₁,h₃]
  refine h₄.trans ?_
  simp only [Real.rpow_natCast,neg_mul] at hh
  rw [div_pow,one_pow,div_right_comm,le_div_iff₀ (sq_pos_of_pos hm)]
  linarith only [hh]

theorem cap_limit_abs (B M : ℝ) : |capLimit B M| = |B| * Real.exp (2*M) := by
  rw [capLimit,abs_div,abs_of_pos (by positivity : 0 < Real.exp (-M)^2),Real.exp_neg,
    inv_pow,div_inv_eq_mul,sq (Real.exp _),← Real.exp_add,two_mul]

theorem first_prices (B : ℝ) :
    ∀ᶠ M in atTop, ∀ {N σ l g : ℝ}, 1 ≤ N → N ≤ M → M ≤ 2*N →
      |g| ≤ 800/Real.sqrt N → |σ⁻¹*l| ≤ 800/Real.sqrt N →
      Alarm.Mass.price (capLimit B M) g M ≤ (1/N)^2/4 ∧
      Alarm.Mass.price (|σ⁻¹| * (thresholdSlope M B*|l|)) (σ⁻¹*l) M ≤ (1/N)^2/4 := by
  filter_upwards [first_price (1600*|B|)] with M h N σ l g hn hl hu hg hs
  have hp := zero_lt_one.trans_le hn
  have hm := hp.trans_le hl
  have hr := Real.sqrt_pos.mpr hp
  have ht : 800/Real.sqrt N ≤ 800 :=
    div_le_self (by norm_num) (Real.one_le_sqrt.mpr hn)
  have hq : (1/M)^2/4 ≤ (1/N)^2/4 := by
    have hv := pow_le_pow_left₀ (by positivity : 0 ≤ 1/M) (one_div_le_one_div_of_le hp hl) 2
    exact div_le_div_of_nonneg_right hv (by norm_num)
  refine ⟨(h ?_ (hg.trans ht)).trans hq,(h ?_ (hs.trans ht)).trans hq⟩
  · rw [cap_limit_abs]
    exact mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg B]) (Real.exp_pos _).le
  have hd : Real.sqrt M ≤ 2*Real.sqrt N := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by rw [mul_pow,Real.sq_sqrt hp.le]; linarith only [hu,hp]⟩
  have hv : |σ⁻¹*l| * Real.sqrt M / Real.pi ≤ 1600 := by
    rw [div_le_iff₀ Real.pi_pos]
    have h₀ := mul_le_mul_of_nonneg_left hd (abs_nonneg (σ⁻¹*l))
    linarith only [h₀,(le_div_iff₀ hr).mp hs,Real.two_le_pi]
  rw [abs_mul,abs_abs,abs_mul,abs_abs,thresholdSlope,abs_div,cap_limit_abs,
    abs_of_pos (div_pos Real.pi_pos (Real.sqrt_pos.mpr hm)),div_div_eq_mul_div]
  have hw := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ |B| * Real.exp (2*M))
  rw [abs_mul] at hw
  convert hw using 1 <;> ring

end Gauge
end Critical.Shield.Method.Vary
