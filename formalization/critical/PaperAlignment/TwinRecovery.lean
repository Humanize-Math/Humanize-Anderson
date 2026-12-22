import PaperAlignment.TwinIdentification
import PaperAlignment.TwinDefinite

/-! Identification from the limiting law by two independent copies.
The outer tail depends on the shape and works for all raw parameters. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout Waves
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

namespace Twin

def Recovers (μ : Law) (j : ℕ) (θ : ℝ) :=
  (∀ᶠ k in atTop, VaryPositive.Positive (matrix μ j k) ∧
    1/(18*scale k) ≤ clippedVariance μ j k ∧
    clippedVariance μ j k ≤ (4*Real.pi^2/Single.beta j+1)/scale k ∧ 1 ≤ Y μ j k) ∧
  Tendsto (reading μ j) atTop (𝓝 θ)

open Trajectory.Chart

theorem standard {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    [StandardBorelSpace Ω] [Nonempty Ω]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∀ᶠ j in atTop, ∀ u m : ℝ, Recovers (Shape.laws φ W u m) j (u + Shape.correction φ) := by
  have ha : 0 < Single.alpha/4 := by unfold Single.alpha; norm_num
  filter_upwards [wave_rows φ W,twin_prices ha] with j hj hpr u m
  obtain ⟨a⟩ := hj u
  obtain ⟨D,δ,hd,h⟩ := a.two_copy_rate hpr m
  constructor
  · filter_upwards [h] with k hk
    exact ⟨definite (coordinates _ _ _).1 hk.1.1,hk.1.2⟩
  have h₀ := (slack_zero D hd).const_mul (shiftPrice 1+1)
  rw [mul_zero] at h₀
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [h,h₀.eventually (gt_mem_nhds hε)] with k hk hu
  rw [Real.dist_eq]
  exact hk.2.trans_lt hu

open Shield.Alarm.Selection

theorem recovery {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∀ᶠ j in atTop, ∀ u m : ℝ, Recovers (Shape.laws φ W u m) j (u + Shape.correction φ) := by
  obtain ⟨Q,⟨U⟩⟩ := countable_white_noise W
  filter_upwards [standard φ U] with j hj u m
  rw [(Shape.family φ W u).independent (Shape.family φ U u)]
  exact hj u m

theorem identifies {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Γ}
    {φ ψ : UnitTorusMollifier}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Γ)}
    {u m v n : ℝ} (h : Shape.laws φ W u m = Shape.laws ψ V v n) :
    u+Shape.correction φ = v+Shape.correction ψ := by
  obtain ⟨j,h₁,h₂⟩ := ((recovery φ W).and (recovery ψ V)).exists
  have hu := (h₁ u m).2
  rw [h] at hu
  exact tendsto_nhds_unique hu (h₂ v n).2

end Twin
end Critical
end
