import Critical.ClockWickSplit

/-! The joined, diagonal and binary terms of the moving Fourier hierarchy. -/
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




def joined₂ (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (p u : Frequencies) :=
  ∑' l, (multiplier a x l:ℂ)*c₃ μ V (p.1,l) (l,p.2) u

def joined₃ (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (p u w : Frequencies) :=
  ∑' l, (multiplier a x l:ℂ)*c₄ μ V (p.1,l) (l,p.2) u w

def crossed (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (p u w : Frequencies) :=
  let l := p.1 + u.1 - u.2
  (multiplier a x l:ℂ)*(c₂ μ V (p.1,l) u * c₂ μ V (l,p.2) w)

def diagonalRate (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (p : Frequencies) :=
  multiplier a x p.1 * Projection.mode μ V p.1 + multiplier a x p.2 * Projection.mode μ V p.2

variable (h : Inputs V D a x) (hs : Stationary μ V x)
include h hs

theorem single_left (p : Frequencies) (g : Frequencies → ℂ) :
    HasSum (fun l => (multiplier a x l:ℂ) * (average μ V (p.1,l)*g (l,p.2)))
      ((multiplier a x p.1:ℂ)*((Projection.mode μ V p.1:ℂ)*g p)) := by
  let f := fun l => (multiplier a x l:ℂ) * (average μ V (p.1,l)*g (l,p.2))
  have hi : HasSum f (f p.1) :=
    hasSum_single _ (fun l hl => by unfold f; rw [off h hs l p.1 hl.symm,zero_mul,mul_zero])
  dsimp only [f] at hi
  rw [diagonal h] at hi
  exact hi

theorem single_right (p : Frequencies) (g : Frequencies → ℂ) :
    HasSum (fun l => (multiplier a x l:ℂ) * (g (p.1,l)*average μ V (l,p.2)))
      ((multiplier a x p.2:ℂ)*(g p*(Projection.mode μ V p.2:ℂ))) := by
  let f := fun l => (multiplier a x l:ℂ) * (g (p.1,l)*average μ V (l,p.2))
  have hi : HasSum f (f p.2) :=
    hasSum_single _ (fun l hl => by unfold f; rw [off h hs p.2 l hl,mul_zero,mul_zero])
  dsimp only [f] at hi
  rw [diagonal h] at hi
  exact hi

theorem single_cross (p u w : Frequencies) :
    HasSum (fun l => (multiplier a x l:ℂ) * (c₂ μ V (p.1,l) u*c₂ μ V (l,p.2) w))
      (crossed μ V a x p u w) := by
  apply hasSum_single (p.1+u.1-u.2)
  intro l hl
  have he : l-p.1+(u.2-u.1) ≠ 0 := by
    rw [show l-p.1+(u.2-u.1) = l-(p.1+u.1-u.2) by abel]
    exact sub_ne_zero.mpr hl
  rw [second_vanish h hs (p.1,l) u he,zero_mul,mul_zero]

theorem contraction₂ (p u : Frequencies) :
    Force.covariance μ (sample D p) (centered μ V u) =
      joined₂ μ V a x p u + (diagonalRate μ V a x p:ℂ)*c₂ μ V p u := by
  obtain ⟨_,hu⟩ := bounded h μ u
  let f := fun q => c₂ μ V q u
  have hh := ((velocity_cov h μ p hu).sub (single_left h hs p f)).sub (single_right h hs p f)
  have he : HasSum (fun l => (multiplier a x l:ℂ)*c₃ μ V (p.1,l) (l,p.2) u)
      (Force.covariance μ (sample D p) (centered μ V u) -
        (diagonalRate μ V a x p:ℂ)*c₂ μ V p u) := by
    convert hh using 1
    · funext l
      rw [link,split₂ h]
      unfold f
      ring
    · simp only [diagonalRate,Complex.ofReal_add,Complex.ofReal_mul,f]
      ring
  exact (sub_eq_iff_eq_add.mp he.tsum_eq.symm)

theorem contraction₃ (p u w : Frequencies) :
    Force.covariance μ (sample D p) (centered μ V u*centered μ V w) =
      joined₃ μ V a x p u w + (diagonalRate μ V a x p:ℂ)*c₃ μ V p u w +
        crossed μ V a x p u w + crossed μ V a x p w u := by
  obtain ⟨_,hu⟩ := bounded h μ u
  obtain ⟨_,hw⟩ := bounded h μ w
  let f := fun q => c₃ μ V q u w
  have hh := ((((velocity_cov h μ p (hu.product hw)).sub (single_left h hs p f)).sub
    (single_right h hs p f)).sub (single_cross h hs p u w)).sub (single_cross h hs p w u)
  have he : HasSum (fun l => (multiplier a x l:ℂ)*c₄ μ V (p.1,l) (l,p.2) u w)
      (Force.covariance μ (sample D p) (centered μ V u*centered μ V w) -
        crossed μ V a x p w u - crossed μ V a x p u w -
          (diagonalRate μ V a x p:ℂ)*c₃ μ V p u w) := by
    convert hh using 1
    · funext l
      change _ = (multiplier a x l:ℂ)*Force.covariance μ (link V p l)
        (centered μ V u*centered μ V w) - _ - _ - _ - _
      rw [link,split₃ h]
      unfold f
      ring
    · simp only [diagonalRate,Complex.ofReal_add,Complex.ofReal_mul,f,Pi.mul_def]
      ring
  exact sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp he.tsum_eq.symm))

end Critical.TwoLoop.Physical.Character
