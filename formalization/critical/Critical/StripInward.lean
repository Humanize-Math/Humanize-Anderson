import Critical.StripThrough

/-! Strict improvement of the closed cap before the observation radius.
It suffices to control one reading at that radius. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open OffBall.Source.Scan
variable {a : Course (Space Ω) m} {i j : ℕ} {R A u x y : ℝ}

structure Inward (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R A : ℝ) : Prop where
  large : 40 ≤ R
  gap : 6*R ≤ A
  reliable : Reliable a P A
  radial : ∀ y, Through a P y R → ∀ j, Face a y j → ∀ i ≤ j, ∀ t ∈ a.r.arc i, t ≤ y →
    Nonempty (Cap.Radial R a.i.variance (heightAt a P i t) (heightAt a P j y)
      (Real.exp (2*(y-t))))

def Margin (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (y R : ℝ) :=
  ∀ i ≤ a.r.k, ∀ t ∈ a.r.arc i, t ≤ y → |heightAt a P i t| ≤ (9*R/2)*a.i.variance

theorem Inward.margin (h : Inward a P R A) (hs : Through a P y R) (hj : Face a y j)
    (hy : |heightAt a P j y/a.i.variance| ≤ 4*R) : Margin a P y R := by
  have hv := a.i.variance_pos
  have hp := h.large
  intro i hi t ht hle
  rcases le_or_gt i j with hij|hji
  · obtain ⟨r⟩ := h.radial y hs j hj i hij t ht hle
    rw [← div_le_iff₀ hv,← show |heightAt a P i t/a.i.variance| =
      |heightAt a P i t|/a.i.variance by rw [abs_div,abs_of_pos hv]]
    by_contra! hbad
    have hc : 0 ≤ |heightAt a P i t/a.i.variance|-r.A/2-r.J := by
      linarith only [hbad,hp,r.cost]
    linarith only [hy,hbad,hp,r.cost,r.run.growth,
      mul_le_mul_of_nonneg_right r.run.one_le hc]
  have he := le_antisymm hle (hj.inside.2.trans ((a.r.logPoint_mono hji).trans ht.1))
  subst t
  have hh := h.reliable.shift hs (by linarith) h.gap ⟨hi,ht⟩ hj
  rw [abs_div,abs_of_pos hv,div_le_iff₀ hv] at hy
  linarith only [hh,hy,abs_sub_abs_le_abs_sub (heightAt a P i y) (heightAt a P j y),
    mul_le_mul_of_nonneg_right hp hv.le,hv]

theorem Inward.held (h : Inward a P R A) (hs : Through a P y R) (hj : Face a y j)
    (hu : |u| ≤ R) (d : Cap.Hold R u (heightAt a P j y) a.i.variance) :
    Margin a P y R :=
  h.margin hs hj (d.reset.small hu)

end Critical.Shield.Method.MeanPath
