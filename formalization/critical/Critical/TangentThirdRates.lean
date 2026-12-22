import Critical.TangentThirdLeading

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartCubicRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartCubicRatesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


open Tangent.Cubic (avg)
local notation "e" => torusOperatorMode 1
variable {W} {Z U V : Ω → ℂ}

variable {s : ℝ} {a₁ a₂ : I → ℝ} {F G : Ω → Op} {j k : I}
local notation "τ₃" => Tangent.Cubic.triple

variable (W) {δ : ℝ} (y : Contact Ω δ)
local notation "R" => y.a.shortGreen y.s
local notation "F₀" => freeNoise φ W i γ

theorem leading_plain (hg : 0 < γ) :
    Tangent.Cubic.Price y.S (24*γ^4) (WickLeading P R F₀ F₀) := by
  have hh := free_tones φ W i hg
  have hv := free_fourth φ W i γ
  have ht : Tones W F₀ (fun k => γ*weight y.S k) := by
    intro j k
    obtain ⟨a,ha,he⟩ := hh j k
    exact ⟨a,ha.trans (le_mul_of_one_le_right hg.le (weight_one y.positive _)),he⟩
  exact (leading_bound (short_symbol y) hg hg.le hh ht hv hv).weaken
    (le_of_eq (by ring))

variable {φ}
theorem leading_length (d : JetSplit φ) (hg : 0 < γ)
    (he : i.ε^2/y.S ≤ 4/t^2) :
    Tangent.Cubic.Price y.S (96*logCost d*(γ^4/t^2))
       (WickLeading P R F₀ (logSource W i d γ)) := by
  have hd := logCost_nn d
  have hh := leading_bound (short_symbol y) hg
    (show 0 ≤ logCost d * γ*(i.ε^2/y.S) from
      mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) y.positive.le))
    (free_tones φ W i hg) (log_tones W i d hg y.positive) (free_fourth φ W i γ)
    (log_fourth W i d γ)
  refine hh.weaken ?_
  have h := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 24*γ^3*(logCost d*γ))
  rw [← mul_assoc (24*γ^3)]
  exact h.trans_eq (by ring)

/-- All three linear arguments are observed on the same white noise.
This vanishing holds before using the spatial translation rule. -/
theorem leading_odd (d : JetSplit φ) (hg : 0 < γ) (r u v a b c : I) :
    τ₃ μ (note (logSource W i d γ) r u) (note F₀ v a) (note F₀ b c) = 0 ∧
    τ₃ μ (note F₀ r u) (note F₀ v a) (note F₀ b c) = 0 := by
  have hf := free_tones φ W i hg
  exact ⟨linear_three ((log_tones W i d hg zero_lt_one).plain r u) (hf.plain v a) (hf.plain b c),
    linear_three (hf.plain r u) (hf.plain v a) (hf.plain b c)⟩

end Critical.Trajectory.FirstContact.Outer.Start
