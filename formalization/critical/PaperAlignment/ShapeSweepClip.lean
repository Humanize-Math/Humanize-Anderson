import PaperAlignment.ShapeChordStart
import Critical.JointOffFocus

/-! Uniform initial conditions on a closed segment. Only the two
endpoint profiles enter the clipping thresholds. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Filter Topology Modes Set
open scoped FixedMass
open TwoLoop.Return.FinitePart Shape
local instance sweepSegmentClipFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {h B β : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (i : Cutoff)
local notation "μ" => (normalProduct P : Measure (Ω × ℝ))


theorem segment_rare {a : ℝ} (ha : 0 < a) :
    ∀ᶠ B in atTop, ∃ T : ℝ, ∀ i : Cutoff, T ≤ i.length → i.strength ≤ 2*Real.pi →
    ∀ {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1),
      (μ).real (changed (segment φ ψ h hh) W B i) ≤ Real.exp (-a*i.length) := by
  obtain ⟨B₁,h₁,N₁,ha'⟩ := rare φ W (show 0 < a+1 by linarith)
  obtain ⟨B₂,h₂,N₂,hc⟩ := rare ψ W (show 0 < a+1 by linarith)
  filter_upwards [eventually_ge_atTop B₁,eventually_ge_atTop B₂] with B h₅ h₆
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro i hi hs h hh
  obtain ⟨hn,hu⟩ := max_le_iff.mp hi
  obtain ⟨hu₁,hu₂⟩ := max_le_iff.mp hu
  refine (changed_segment φ ψ W hh i (h₁.le.trans h₅)).trans ((add_le_add
    ((endpoint_bound φ W i h₁.le h₅).trans (ha' i hu₁ hs))
    ((endpoint_bound ψ W i h₂.le h₆).trans (hc i hu₂ hs))).trans ?_)
  rw [← two_mul]
  have he : 2 ≤ Real.exp i.length := by linarith only [hn,Real.add_one_le_exp i.length]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  exact le_of_eq (by ring)

theorem segment_clip {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ B in atTop, ∀ {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1),
      Shield.Alarm.OffBall.Clipping W (segment φ ψ h hh) H B := by
  filter_upwards [segment_rare φ ψ (Seed.copy W 0) (show 0 < H + 1 by linarith)] with B hB h hh
  obtain ⟨T,ht⟩ := hB
  exact ⟨T,fun i hi hs => ht i hi hs hh⟩

end Critical.Seed
end
