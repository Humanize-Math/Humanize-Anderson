import PaperAlignment.PowerMicroSlice

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Micro
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
open Alarm.OffBall Tangent.Even Tangent.Even.Pieces

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
   {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
   {ε ρ : ℝ} {D : Set UnitTorus} {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local notation "Pair" => (ℕ → Ω) × (ℕ → Ω)

theorem bound_square {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℂ}
    {B : ℝ} (h : Bound μ (2*n) F B) (hn : 0 < n) :
    Bound μ n (fun z => ‖F z‖^2) (B^2) := by
  have hn' : 2*n ≠ 0 := by omega
  refine Bound.of_moment hn.ne' (sq_nonneg _) (h.measured.norm.pow 2) ?_ ?_
  · simpa only [Real.norm_of_nonneg (sq_nonneg _),← pow_mul] using h.mem.integrable_norm_pow hn'
  · simpa only [Real.norm_of_nonneg (sq_nonneg _),← pow_mul] using h.moment hn'

def energy (φ : UnitTorusMollifier) (k : ℕ) (u : ℝ) (z : Pair) : ℝ :=
  ∫ x : UnitTorus, ‖noiseDiff W φ k u (z,x)‖^2

theorem energy_meas (φ : UnitTorusMollifier) (k : ℕ) (u : ℝ) :
    Measurable (energy W φ k u) :=
  ((noiseDiff_meas W φ k u).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem energy_local (φ : UnitTorusMollifier) (k : ℕ) (hε : 0 < ε) (y : UnitTorus) {r : ℝ}
    (hr : ε*φ.radius + ρ < r) :
    energy W φ k ε =ᵐ[insideRefresh W y ρ]
      (fun z => ∫ x in Metric.ball y r, ‖noiseDiff W φ k ε (z,x)‖^2) := by
  letI : IsProbabilityMeasure (insideRefresh W y ρ) := by unfold insideRefresh; infer_instance
  let G := fun w : Pair × UnitTorus => ‖noiseDiff W φ k ε w‖^2
  have hm : Measurable G := (noiseDiff_meas W φ k ε).norm.pow_const 2
  let S := Metric.ball y r
  have hs : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have ha : ∀ᵐ z ∂insideRefresh W y ρ, ∀ᵐ x ∂(volume : Measure UnitTorus),
      G (z,x) = S.indicator (fun t => G (z,t)) x := by
    refine (Measure.ae_ae_comm (p:=fun z x => G (z,x) = S.indicator (fun t => G (z,t)) x)
      (measurableSet_eq_fun hm (hm.indicator (measurable_snd hs)))).mpr ?_
    filter_upwards with x
    by_cases hx : x ∈ S
    · exact .of_forall fun z => (Set.indicator_of_mem hx (fun t => G (z,t))).symm
    have hu := hr.trans_le (le_of_not_gt (fun h => hx (Metric.mem_ball.mpr h)))
    filter_upwards [noiseDiff_zero W φ k hε x y hu] with z hz
    rw [Set.indicator_of_not_mem hx]
    simp only [G,hz,sq,zero_mul]
  filter_upwards [ha] with z hz
  rw [← integral_indicator hs]
  exact integral_congr_ae hz

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end
