import Critical.ResetBridge
import Critical.MeterMomentGap

/-! The variational estimate on each schedule is pathwise.
Bound the absolute change before integrating out the common noise. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance meterAbsoluteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact

variable {b : Course (Space Ω) m} {n' t : ℝ} {y z : Contact (Space Ω) β}


theorem Solution.field_eq (h : Solution a i t y) : courseField a i t = y.field := by
  rw [courseField,← h.symbol,← h.phase,← h.time]
  exact funext y.arc_field

theorem scalar_majorant (P : ProbabilityMeasure Ω) (q : Plan β) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → Same a b → j ≤ b.r.k →
      Solution a i t y → Solution b j t z → Paid W b n' j →
      Chargeable (supply P) y.response a.τ (2/β) β M →
      ∃ F : Space Ω → ℝ, Integrable F (supply P) ∧ (∀ w, 0 ≤ F w) ∧
        (∀ w, Alarm.Kernel.constant y.field w - Alarm.Kernel.constant z.field w ≤ F w) ∧
        (∫ w, F w ∂supply P) ≤ Real.exp (-(β*M)/60) := by
  filter_upwards [aggregate P q (2/β)] with M h
  intro W m a b n n' i j t y z sa sb he hj hy hz hb hu
  obtain ⟨F,hF,hg,hp⟩ := h sb hj hb he.time hu
  have ha := hy.symbol.trans (he.symbol.trans hz.symbol.symm)
  have ht := neg_injective (hy.time.trans hz.time.symm)
  have hf (w) : Alarm.Kernel.constant y.field w - Alarm.Kernel.constant z.field w ≤ F w := by
    refine (y.upper_price z ha ht hy.unit w).trans (le_trans ?_ (hg w))
    rw [hy.phase,hz.phase]
    refine sub_le_sub_left ?_ _
    rw [Energy,← he.start]
    exact sa.increasing y.response i w
  exact ⟨F,hF,fun w => (sub_nonneg.mpr (sb.increasing y.response j w)).trans (hg w),hf,hp⟩

theorem scalar_gap (P : ProbabilityMeasure Ω) (q : Plan β) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → Same a b → Same b a →
      i ≤ a.r.k → j ≤ b.r.k → Solution a i t y → Solution b j t z →
      Paid W a n i → Paid W b n' j →
      Chargeable (supply P) y.response a.τ (2/β) β M →
      Chargeable (supply P) z.response b.τ (2/β) β M →
      (∫ w, |Alarm.Kernel.constant y.field w - Alarm.Kernel.constant z.field w| ∂supply P) ≤
        2*Real.exp (-(β*M)/60) := by
  filter_upwards [scalar_majorant P q] with M h
  intro W m a b n n' i j t y z sa sb he hf hi hj hy hz ha hb hu hv
  obtain ⟨F,hF,hF',h₁,hf'⟩ := h sa sb he hj hy hz hb hu
  obtain ⟨G,hG,hG',h₂,hg'⟩ := h sb sa hf hi hz hy ha hv
  have hh (w) : |Alarm.Kernel.constant y.field w - Alarm.Kernel.constant z.field w| ≤
      F w + G w :=
    abs_sub_le_iff.mpr ⟨(h₁ w).trans (le_add_of_nonneg_right (hG' w)),
      (h₂ w).trans (le_add_of_nonneg_left (hF' w))⟩
  refine (integral_mono ((hy.integrable P).sub' (hz.integrable P)).abs (hF.add hG) hh).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hF hG,two_mul]
  exact add_le_add hf' hg'

end Critical.Shield.Reset
