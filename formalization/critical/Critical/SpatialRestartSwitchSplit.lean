import Critical.SpatialRestartSwitchHolder



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderSplitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance switchHeaderSplitProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Even
variable {X Y : Slot Ω} {E : Set Ω} [IsProbabilityMeasure μ]
  {σ : ℝ}

theorem separated_switch (hs : 0 < s) (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (hm : MeasurableSet E) (he : μ.real E ≤ Real.exp (-(8*t)))
    (hx : Bound μ 8 X.value (1/s^3)) (hy : Bound μ 8 Y.value (1/s^3))
    (hx' : Integrable X.tangent μ) (hy' : Integrable Y.tangent μ)
    (ha : Capped μ 4 X.tangent (σ*Real.exp t/s^3))
    (hb : Capped μ 4 Y.tangent (σ*Real.exp t/s^3))
    (hp : ∀ z ∉ E, ‖X.value z-Y.value z‖ ≤ Real.exp (-(2*t))/s^3)
    (hd : Capped μ 4 (Eᶜ.indicator (X.tangent-Y.tangent)) (σ*Real.exp (-(2*t))/s^3)) :
    SwitchSlot μ X Y s t σ := by
  constructor
  · rw [show 3/s^3 = 3*(1/s^3) by ring]
    refine dropped_switch ht hm he (by decide) (by decide) (by norm_num) hx hy ?_
    have hb' : 0 ≤ Real.exp (-(2*t))/s^3 := by positivity
    have hh : Bound μ 8 (fun _ => Real.exp (-(2*t))/s^3) (Real.exp (-(2*t))/s^3) :=
      Bound.constant (Real.norm_of_nonneg hb').le
    refine Bound.mono (Bound.major hh ((hx.measured.sub hy.measured).indicator hm.compl) ?_) ?_
    · filter_upwards with z
      rw [Real.norm_of_nonneg hb']
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_not_mem (show z ∉ Eᶜ from fun h' => h' hz),norm_zero]
        exact hb'
      rw [Set.indicator_of_mem (Set.mem_compl hz),Pi.sub_apply]
      exact hp z hz
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [ht])) (by positivity)
  rw [show σ*Real.exp t*(3/s^3) = 3*(σ*Real.exp t/s^3) by ring]
  refine dropped_switch ht hm he (by decide) (by decide) (by norm_num)
    (ha.bound hx'.1) (hb.bound hy'.1) ((hd.bound ((hx'.1.sub hy'.1).indicator hm.compl)).mono ?_)
  rw [div_mul_eq_mul_div,mul_assoc,←Real.exp_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [ht])) hσ) (by positivity)

end Warm
end Critical.Tangent.Cubic

