import Critical.SpatialRestartPairSpec



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderPairHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance switchHeaderPairHeatProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local notation "π₄" => Measure.prod (ν) (ν)
variable {U : Tap → Slot Ω} {V : Channels Ω} {σ N : ℝ} {k i j l a' : I}

def restorePair (s : ℝ) (i j l a : I) := Real.exp ((s/32)*
  (frequency i + frequency j + frequency l + frequency a))

theorem restore_pair (s : ℝ) (i j l a : I) :
    (restorePair s i j l a : ℂ) * (((leg s i:ℂ)*leg s j)*((leg s l:ℂ)*leg s a)) = 1 := by
  simp only [← Complex.ofReal_mul,restorePair,leg,← Real.exp_add]
  have hu : s/32*(frequency i+frequency j+frequency l+frequency a) +
      (-(s/32)*frequency i+ -(s/32)*frequency j+
        (-(s/32)*frequency l+ -(s/32)*frequency a)) = 0 := by ring
  rw [hu,Real.exp_zero,Complex.ofReal_one]

theorem restore_gap (hs : 0 < s) (hk : s*frequency k ≤ 1) (hi : frequency i ≤ frequency k)
    (hj : frequency j ≤ frequency k) (hl : frequency l ≤ frequency k)
    (ha : frequency a' ≤ frequency k) :
    ‖(restorePair s i j l a' : ℂ) - 1‖ ≤ Real.sqrt (s*frequency k) := by
  let t := (s/32)*(frequency i+frequency j+frequency l+frequency a')
  have hf (d : I) : 0 ≤ frequency d := squareSum_nonneg _
  have ht : 0 ≤ t := mul_nonneg (by positivity)
    (add_nonneg (add_nonneg (add_nonneg (hf _) (hf _)) (hf _)) (hf _))
  have hu : t ≤ s*frequency k/8 := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hi hs.le, mul_le_mul_of_nonneg_left hj hs.le,
      mul_le_mul_of_nonneg_left hl hs.le, mul_le_mul_of_nonneg_left ha hs.le]
  have hb : (1-t)*Real.exp t ≤ 1 := by
    rw [← le_div_iff₀ (Real.exp_pos _),one_div,← Real.exp_neg]
    linarith only [Real.add_one_le_exp (-t)]
  have he : Real.exp t ≤ 2 := by
    nlinarith only [hb,mul_nonneg (by linarith only [hu,hk] : 0 ≤ 1/2-t) (Real.exp_pos t).le]
  change ‖(Real.exp t : ℂ) - 1‖ ≤ _
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht))]
  refine le_trans (b := s*frequency k) ?_ (Real.le_sqrt_of_sq_le ?_)
  · nlinarith only [hb,mul_le_mul_of_nonneg_left he ht,hu,ht]
  · nlinarith only [mul_le_mul_of_nonneg_left hk (mul_nonneg hs.le (hf k))]

end Warm
end Critical.Tangent.Cubic

