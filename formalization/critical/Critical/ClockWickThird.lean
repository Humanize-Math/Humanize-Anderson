import Critical.ClockWickAxis

/-! The three distinguished slots of the differentiated connected third moment. -/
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




def thirdIntegrand (μ : Measure Z) (V D : Z → UnitTorusOperator) (k : Grid 4) (z : Z) :=
  centeredMode μ D z * squared 0 k (V z) (Projection.mode μ V 0) +
  centeredMode μ V z * pairSlope 0 k (V z) (D z) (Projection.mode μ V 0) (Projection.mode μ D 0)

def thirdJoined (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (k : Grid 4) :=
  (joined₃ μ V a x (0,0) (k,0) (0,k)).re + 2*(joined₃ μ V a x (k,0) (0,k) (0,0)).re

def thirdCrossed (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (k : Grid 4) :=
  (crossed μ V a x (0,0) (k,0) (0,k)).re + (crossed μ V a x (0,0) (0,k) (k,0)).re +
  2*((crossed μ V a x (k,0) (0,k) (0,0)).re + (crossed μ V a x (k,0) (0,0) (0,k)).re)

def thirdOutput (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (k : Grid 4) :=
  thirdCrossed μ V a x k + thirdJoined μ V a x k +
  (diagonalRate μ V a x (0,0)+2*diagonalRate μ V a x (k,0))*component μ V k

variable (h : Inputs V D a x) (hs : Stationary μ V x)
include h hs

theorem third_velocity_at (k : Grid 4) (z : Z) :
    thirdIntegrand μ V D k z =
      (centered μ D (0,0) z * (centered μ V (k,0) z * centered μ V (0,k) z)).re +
      2*(centered μ D (k,0) z * (centered μ V (0,k) z * centered μ V (0,0) z)).re := by
  have hd : centered μ D (0,0) z = (centeredMode μ D z:ℂ) :=
    (velocity_actual h hs 0 0 z).trans (h.derivative.center_mode μ z)
  have hz : centered μ V (0,0) z = (centeredMode μ V z:ℂ) :=
    (actual h hs 0 0 z).trans (h.field.center_mode μ z)
  rw [thirdIntegrand,hd,hz,pair_velocity_at h hs,
    show centered μ V (0,k) z = conj (centered μ V (k,0) z) from reverse h μ (k,0) z,
    Complex.mul_conj,← Complex.sq_norm,actual h hs]
  simp only [squared,Physical.centered,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem third_output (k : Grid 4) :
    (∫ z, thirdIntegrand μ V D k z ∂μ) = thirdOutput μ V a x k := by
  obtain ⟨_,hD⟩ := velocity_center h μ (k,0)
  obtain ⟨_,hE⟩ := velocity_center h μ (0,0)
  obtain ⟨_,hV⟩ := bounded h μ (k,0)
  obtain ⟨_,hU⟩ := bounded h μ (0,k)
  obtain ⟨_,hW⟩ := bounded h μ (0,0)
  have hi := hE.product (hV.product hU)
  have hj := hD.product (hU.product hW)
  have h₀ : Integrable _ μ := hi.integrable
  have h₁ : Integrable _ μ := hj.integrable
  have he (p u w) := contraction₃ h hs p u w
  have he₀ := he (0,0) (k,0) (0,k)
  have he₁ := he (k,0) (0,k) (0,0)
  rw [velocity_product h μ (0,0) (show CBound (centered μ V (k,0)*centered μ V (0,k)) _ from
    hV.product hU), (third_moment h hs k).1] at he₀
  rw [velocity_product h μ (k,0) (show CBound (centered μ V (0,k)*centered μ V (0,0)) _ from
    hU.product hW), (third_moment h hs k).2] at he₁
  have hi' {f : Z → ℂ} (h : Integrable f μ) : Integrable (fun z => (f z).re) μ := h.re
  simp only [third_velocity_at h hs,integral_add (hi' h₀) ((hi' h₁).const_mul 2),integral_const_mul,
    real_total _ h₀,real_total _ h₁]
  simp only [Pi.mul_apply] at he₀ he₁
  rw [he₀,he₁]
  simp only [thirdOutput,thirdJoined,thirdCrossed,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

end Critical.TwoLoop.Physical.Character
