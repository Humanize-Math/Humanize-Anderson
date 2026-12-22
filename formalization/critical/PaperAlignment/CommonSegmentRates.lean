import PaperAlignment.CommonSegmentAccount
import PaperAlignment.SecantRate

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


open Meter.Trace.Growth
local notation "I₀" => continuum

variable {S : Meter.Table (Space Ω)} {a U : Coordinates.Kinetic} {V d Z η : ℝ} {w₀ w₁ : Fast}
local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))


theorem secant_rates (hb : 0 < β) (hB : 0 < B) (hd : 0 < δ) (hu : δ < 1/2)
    (hk : Ample K) (hA : Meter.Trace.Near A) :
    ∀ᶠ N in atTop, N^(-(2*δ)) ≤ β/1000 ∧
      ∀ L : ℝ, N ≤ L → SecantRates β B L N δ A K := by
  have hn : Tendsto (fun n : ℝ => net (1/100) (Real.sqrt n)/n) atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_neg_atTop zero_lt_one).const_mul 101).add
      (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num))
    rw [mul_zero,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with n h
    exact (net_sqrt h).symm
  have hm := hn.const_mul (Meter.Trace.wireCost none)
  have hc := (tendsto_rpow_neg_atTop hd).const_mul K
  rw [mul_zero] at hm hc
  have ht := tendsto_rpow_neg_atTop (mul_pos zero_lt_two hd)
  have hs : Tendsto (fun n : ℝ => 1/Real.sqrt n) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      tendsto_id.inv_tendsto_atTop.sqrt
  have hr : 0 < Meter.radius := Meter.radius_pos
  have hπ : ∀ᶠ n : ℝ in atTop, 2*Real.pi*Real.sqrt (radiusTime (-n/100)) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1000:ℝ)] with n hn
    rw [radiusTime,Real.sqrt_sq (Real.exp_pos _).le,neg_div,Real.exp_neg,
      ←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith only [Real.pi_le_four,Real.add_one_le_exp (n/100),hn]
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp (secant_root_windows hb)
  let c := 1+Real.log (8*(2+1+B+1))/2
  filter_upwards [chord_fine K A hd hu,hπ,eventually_ge_atTop L₀,eventually_ge_atTop (4*c/β),
    eventually_ge_atTop (Real.log 32),eventually_ge_atTop (1:ℝ),
    hm.eventually (ge_mem_nhds (by positivity : 0 < (β/8)/(2*Real.pi^2))),
    hc.eventually (ge_mem_nhds (by positivity : 0 < β/1000)),
    ht.eventually (ge_mem_nhds (by positivity : 0 < β/1000)),
    hs.eventually (ge_mem_nhds (by positivity : 0 < β/2048)),
    hs.eventually (ge_mem_nhds (half_pos hr)),ht.eventually (ge_mem_nhds (half_pos hr))]
    with N hf hπ hL he hl hn hw hfee h₁ h₂ h₃ h₄
  refine ⟨h₁,?_⟩
  intro L h
  have hs' := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hf.fine.positive) (Real.sqrt_le_sqrt h)
  refine ⟨hB,hf,hk,hA,hd.le,hw,hfee,?_,h₀ L (hL.trans h),hs'.trans h₂,?_,hπ,?_⟩
  · have hh := (div_le_iff₀ hb).mp (he.trans h)
    change c ≤ _
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm c,mul_comm β]
    exact hh
  · linarith only [hl,h,hn]
  exact (add_le_add (hs'.trans h₃) h₄).trans_eq (add_halves _)

#print axioms secant_rates
end Gauge
end Critical.Shield.Method.Vary
