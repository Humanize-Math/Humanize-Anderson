import Critical.ClockCutQuartet

/-! Fourier propagation inside a fourth cumulant follows from multilinearity of the covariance identities. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}




namespace FourPoint

def LinearSeries (V D : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (p : Frequencies) (F : (Z → ℂ) → ℂ) :=
  HasSum (fun l => (multiplier a x l:ℂ)*F (link V p l)) (F (sample D p))

variable {p : Frequencies} {F H : (Z → ℂ) → ℂ}

omit [MeasurableSpace Z] in
theorem LinearSeries.sub (h : LinearSeries V D a x p F) (e : LinearSeries V D a x p H) :
    LinearSeries V D a x p (fun X => F X - H X) := by
  simpa only [LinearSeries,mul_sub] using HasSum.sub h e

omit [MeasurableSpace Z] in
theorem LinearSeries.right (h : LinearSeries V D a x p F) (c : ℂ) :
    LinearSeries V D a x p (fun X => F X * c) := by
  simpa only [LinearSeries,mul_assoc] using HasSum.mul_right c h

theorem LinearSeries.irrel (h : LinearSeries V D a x p F) (hi : Inputs V D a x)
    (he : ∀ {X M}, CBound X M → F X = H X) : LinearSeries V D a x p H := by
  have hh (l) := he (link_bound hi p l).choose_spec
  unfold LinearSeries at *
  simp_rw [← hh,← he (velocity_bound hi p).choose_spec]
  exact h

variable (hi : Inputs V D a x) (μ : Measure Z) [IsProbabilityMeasure μ] (q : Frequencies)
include hi

theorem series_one :
    LinearSeries V D a x p (fun X => ∫ z, X z ∂μ) := by
  simpa only [LinearSeries,mul_one] using (velocity_average hi μ p
    (show CBound (fun _ : Z => (1:ℂ)) 1 from ⟨measurable_const, zero_le_one,fun _ => norm_one.le⟩))

variable {U W Y : Z → ℂ} {M N B : ℝ}

theorem series_product (hu : CBound U M) (hw : CBound W N) :
    LinearSeries V D a x p (fun X => Force.covariance μ (X*U) W) := by
  have h := (velocity_average hi μ p (hu.product hw)).sub
    ((velocity_average hi μ p hu).mul_right (∫ z, W z ∂μ))
  simpa only [LinearSeries,Force.covariance,Pi.mul_apply,mul_sub,mul_assoc] using h

theorem series_two (hu : CBound U M) :
    LinearSeries V D a x p (fun X => uvOrderedCumulant μ ![X,U]) := by
  simp_rw [uvOrderedCumulant_two]
  exact velocity_cov hi μ p hu

theorem series_three (hu : CBound U M) (hw : CBound W N) :
    LinearSeries V D a x p (fun X => uvOrderedCumulant μ ![X,U,W]) := by
  have h := ((series_product (p:=p) hi μ hu hw).sub
    ((series_one hi μ).right (uvOrderedCumulant μ ![U,W]))).sub
      ((series_two hi μ hw).right (∫ z, U z ∂μ))
  refine h.irrel hi ?_
  intro X K hx
  rw [Force.split_two μ hx hu hw]
  ring

theorem series_four (hu : CBound U M) (hw : CBound W N) (hy : CBound Y B) :
    LinearSeries V D a x p (fun X => uvOrderedCumulant μ ![X,U,W,Y]) := by
  have h₀ : LinearSeries V D a x p (fun X => uvOrderedCumulant μ ![X*U,W,Y]) := by
    have hz : LinearSeries V D a x p (fun X => uvOrderedCumulant μ ![X*U,Y]) := by
      simp_rw [uvOrderedCumulant_two]
      exact series_product hi μ hu hy
    refine (((series_product (p:=p) hi μ (hu.product hw) hy).sub
      ((show LinearSeries V D a x p (fun X => ∫ z, X z*U z ∂μ) from velocity_average hi μ p hu).right
        (uvOrderedCumulant μ ![W,Y]))).sub (hz.right (∫ z, W z ∂μ))).irrel hi ?_
    · intro X K hx
      rw [show (fun z => U z * W z) = U*W from rfl,← mul_assoc,Force.split_two (X:=X*U) μ (hx.product hu) hw hy]
      simp only [Pi.mul_apply]
      ring
  have h₁ := (((h₀.sub ((series_one hi μ).right (uvOrderedCumulant μ ![U,W,Y]))).sub
    ((series_three hi μ hw hy).right (∫ z, U z ∂μ))).sub
      ((series_two hi μ hw).right (uvOrderedCumulant μ ![U,Y]))).sub
      ((series_two hi μ hy).right (uvOrderedCumulant μ ![U,W]))
  refine h₁.irrel hi ?_
  intro X K hx
  rw [Force.split_three μ hx hu hw hy]
  ring

end FourPoint
end Critical.TwoLoop.Physical.Character

