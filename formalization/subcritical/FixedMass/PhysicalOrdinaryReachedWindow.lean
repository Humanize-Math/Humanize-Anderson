import FixedMass.PhysicalLateGeometricPointBounds

/-! Data of one reached ordinary window of the physical screening schedule. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval

noncomputable section
namespace FixedMass

structure PhysicalOrdinaryReachedWindow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α)
    (L δ a B H noiseReach tailRate rareRate A z₀ z₁ T : ℝ) (U : ScreeningPotentialSection Ω)
    {N : ℕ} (q : Fin N → ScreeningRadius) : Prop where
  clock_lower : (N:ℝ)*Real.log a ≤ T
  clock_upper : T ≤ ((N+1:ℕ):ℝ)*Real.log a
  radius_le_half : r₀*Real.exp T ≤ 1/2
  radius_periodic : 2*Real.pi*(r₀*Real.exp T) ≤ 1
  heat_time_small : 4*(α*(r₀*Real.exp T)^2) ≤ 1
  heat_periodic : 2*Real.sqrt (4*α) ≤ 1/(r₀*Real.exp T)
  stage_geometry : ∀ j : Fin N, (q j).radius = screeningRadius r₀ a (j.val+1) ∧
    (q j).width = B*(q j).radius ∧ (q j).width ≤ 8 ∧ 0 < (q j).delta
  input_reach : ∀ (j : ℕ) (hj : j ≤ N),
    screeningScheduleInputReach (q ∘ Fin.castLE hj)+noiseReach ≤ H*(r₀*Real.exp ((j:ℝ)*Real.log a))
  gap : ∀ (j : ℕ) (hj : j ≤ N),
    ∀ v ∈ Icc ((j:ℝ)*Real.log a) (if j=N then T else ((j+1:ℕ):ℝ)*Real.log a), ∀ p,
      physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ
        ((physicalScreeningValidOnProduct hm U (q ∘ Fin.castLE hj)).operator p)
  rough : ∀ (j : ℕ) (hj : j ≤ N) (v w : ℝ),
    v ∈ Icc ((j:ℝ)*Real.log a) (if j=N then T else ((j+1:ℕ):ℝ)*Real.log a) →
    w ∈ Icc z₀ z₁ →
    physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE hj) v w ≤ A*Real.exp (-(tailRate*L*w^2))
  activation : ∀ j : Fin N, let q₀ := q ∘ Fin.castLE (Nat.le_of_lt j.isLt);
    physicalScreeningProductLaw P L q₀ {p | screeningEnergy m hm (q j)
      (physicalScreeningOnProduct m hm U q₀) p 0 < 5*(q j).delta} ≤
      ENNReal.ofReal (Real.exp (-(rareRate*L)))

def PhysicalOrdinaryPastRough {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α)
    (L a rate A z₀ z₁ : ℝ) (U : ScreeningPotentialSection Ω) {N : ℕ} (q : Fin N → ScreeningRadius) : Prop :=
  ∀ (j : ℕ) (hj : j < N) (v w : ℝ),
    v ∈ Icc ((j:ℝ)*Real.log a) (((j+1:ℕ):ℝ)*Real.log a) → w ∈ Icc z₀ z₁ →
    physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE hj.le) v w ≤ A*Real.exp (-(rate*L*w^2))

end FixedMass
