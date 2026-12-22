import Critical.ResetFlow
import Critical.ResetContact

/-! Compare a pair of responses. Only the schedule being charged
must have its activation probabilities controlled. The estimate is
one-sided, as required at a face where the other mask is not yet
known to be rare. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact

variable {b : Course (Space Ω) m} {n' t : ℝ} {y z : Contact (Space Ω) β}

structure Same (a b : Course (Space Ω) m) : Prop where
  symbol : a.a = b.a
  start : a.pre 0 = b.pre 0
  time : a.τ ≤ 9*b.τ

theorem upper (P : ProbabilityMeasure Ω) (q : Plan β) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → Same a b → j ≤ b.r.k →
      Solution a i t y → Solution b j t z → Paid W b n' j →
      Chargeable (supply P) y.response a.τ (2/β) β M →
      heightAt a P i t - heightAt b P j t ≤ Real.exp (-(β*M)/60) := by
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
  rw [hy.scalar P,hz.scalar P,← mul_sub,← integral_sub (hy.integrable P) (hz.integrable P)]
  have he' := integral_mono ((hy.integrable P).sub (hz.integrable P)) hF hf
  exact (mul_le_mul_of_nonneg_left (he'.trans hp) (by unfold radiusTime; positivity)).trans
    (mul_le_of_le_one_left (Real.exp_pos _).le hy.radius)

theorem compare (P : ProbabilityMeasure Ω) (q : Plan β) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → Same a b → Same b a →
      i ≤ a.r.k → j ≤ b.r.k → Solution a i t y → Solution b j t z →
      Paid W a n i → Paid W b n' j →
      Chargeable (supply P) y.response a.τ (2/β) β M →
      Chargeable (supply P) z.response b.τ (2/β) β M →
      |heightAt a P i t - heightAt b P j t| ≤ Real.exp (-(β*M)/60) := by
  filter_upwards [upper P q] with M h
  intro W m a b n n' i j t y z sa sb he hf hi hj hy hz ha hb hu hv
  exact abs_sub_le_iff.mpr ⟨h sa sb he hj hy hz hb hu,h sb sa hf hi hz hy ha hv⟩

end Critical.Shield.Reset
