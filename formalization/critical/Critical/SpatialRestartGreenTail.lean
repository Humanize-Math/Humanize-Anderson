import Critical.SpatialRestartGreenSpeed

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

open Alarm.OffBall.Source Tangent.Even
variable {N M K B : ℝ} {μ : Measure Y} [IsFiniteMeasure μ]

theorem tail {F : Y → ℝ} {p : ℕ} (hp : p ≠ 0) (hK : 0 < K)
    (h : Bound μ p F (K*Real.exp (-1))) :
    μ.real {z | K < F z} ≤ Real.exp (-(p:ℝ)) := by
  have hh := (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun z => pow_nonneg (norm_nonneg (F z)) p)
    (h.mem.integrable_norm_pow hp) (K^p)).trans (h.moment hp)
  have he : {z | K < F z} ⊆ {z | K^p ≤ ‖F z‖^p} := fun z hz =>
    pow_le_pow_left₀ hK.le ((le_of_lt (show K < F z from hz)).trans (le_abs_self _)) _
  refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left (measureReal_mono he)
    (pow_nonneg hK.le p)).trans (hh.trans_eq ?_)) (by positivity)
  rw [mul_pow,←Real.exp_nat_mul]
  ring_nf

theorem Scheme.pressure_tail (g : Scheme β B) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ N in atTop, ∀ {M w : ℝ}, N ≤ M → 0 < w → ∀ {a b : Contact Y β},
      b.S = w^2 → Real.exp (-a.s) ≤ 1 → b.S ≤ a.S → a.S/b.S ≤ N^(1/10000:ℝ) →
      (∀ u : PT, Bound μ (2*orderAt M)
        (fun z => physicalHeatSmoothedKernel (cold b) (b.field z) u)
        (Arc.weight w u.1 u.2*(K*Arc.Scale.price M (2*orderAt M)/w^6))) →
      ∀ x : UnitTorus, μ.real {z | N^(-1/3:ℝ) < pressure b z x (Real.exp (-a.s)) g.κ} ≤
        Real.exp (-(2*N^(1/8:ℝ))) := by
  filter_upwards [pressure_price (mul_nonneg g.price_nn hK),eventually_ge_atTop (1:ℝ)]
    with N hh hn
  intro M w hm hw a b hb hu hl hr hv x
  have hp := zero_lt_one.trans_le hn
  have ho := orderAt_pos (hp.trans_le hm)
  have he := g.pressure_estimate a b hw hb x hu hl ho.ne'
    (mul_nonneg hK (Arc.Scale.pos (hn.trans hm) (2*orderAt M)).le) hv
  have hc := hh hm (div_nonneg a.positive.le b.positive.le) hr
  rw [mul_assoc g.price K, mul_assoc g.price] at hc
  refine le_trans (tail (by positivity : 2*orderAt M ≠ 0)
    (by positivity : 0 < N^(-1/3:ℝ)) (he.mono (le_trans (le_of_eq ?_) hc))) ?_
  · ring
  · rw [Real.exp_le_exp,neg_le_neg_iff]
    push_cast
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hp.le hm (by norm_num :
      (0:ℝ) ≤ 1/8)).trans (Nat.le_ceil _)) (by norm_num)

end Critical.Shield.Method.Vary.Gauge.Board.Green
