import Critical.AnnulusFreeIdentity
import Critical.AnnulusFreeReality
import Critical.AnnulusFreeDisplace
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensColumnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

/-- The input tests use time t/16. The output time σ r² is independent
of the annular mesh, once the mesh ratio exceeds the fixed cutoff. -/
structure Aperture (r t : ℝ) where
  σ : ℝ
  positive : 0 < σ
  small : σ ≤ 1
  room : 2*t ≤ (σ*r)^2

namespace Aperture
variable {r t : ℝ} (q : Aperture r t) (hr : 0 < r) (ht : 0 < t)
  (h : 2*t ≤ r^2) (hu : r^2 ≤ 1) (a : HeatSymbol) (c : ℝ)

def span : ℝ := q.σ*r^2-t/16 - ((q.σ*r)^2/128+((q.σ*r)^2/512+(q.σ*r)^2/512))

theorem lower : (q.σ*r)^2/64 ≤ q.span := by
  unfold span
  have hh : (q.σ*r)^2 ≤ q.σ*r^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (show q.σ^2 ≤ q.σ by nlinarith only [mul_le_mul_of_nonneg_left q.small q.positive.le]) (sq_nonneg _)
  linarith only [q.room,hh,sq_nonneg (q.σ*r)]

theorem scale (hr : 0 < r) : 0 < q.σ*r := mul_pos q.positive hr

theorem span_pos (hr : 0 < r) : 0 < q.span := by
  have he := q.scale hr
  exact lt_of_lt_of_le (by positivity) q.lower

theorem window (hr : 0 < r) : 0 < q.σ*r^2-t/16 := by
  have hp := q.span_pos hr
  unfold span at hp
  linarith only [hp,sq_nonneg (q.σ*r)]

def inbound (y : UnitTorus) :=
  ((c*r^4:ℝ):ℂ) • rescale ht h hu a (physicalHeatVector (q.span_pos hr) y)

def outgoing (y : UnitTorus) :=
  ((c*r^4:ℝ):ℂ) • rescale ht h hu a (physicalHeatVector (q.window hr) y)

def beam (y z : UnitTorus) :=
  ⟪sampler (q.scale hr) z,smooth (q.scale hr)
    (smooth (q.scale hr) (q.inbound hr ht h hu a c y))⟫_ℂ

theorem beam_cont (y : UnitTorus) : Continuous (q.beam hr ht h hu a c y) := by
  have hp := q.scale hr
  exact (continuous_physicalHeatVector (L:=1) (show 0 < (q.σ*r)^2/128 by positivity)).inner
    continuous_const

theorem beam_ae (y : UnitTorus) :
    q.beam hr ht h hu a c y =ᵐ[(volume : Measure UnitTorus)]
      ⇑(q.outgoing hr ht h hu a c y) := by
  let V := q.inbound hr ht h hu a c y
  have hs := q.scale hr
  have hp : 0 < (q.σ*r)^2/128 := by positivity
  have hq : 0 < (q.σ*r)^2/512 := by positivity
  let D := smooth hs (smooth hs V)
  have he : torusFourierHeat ((q.σ*r)^2/128) hp.le D = q.outgoing hr ht h hu a c y := by
    dsimp only [D,V,smooth,inbound,outgoing]
    rw [map_smul,map_smul,map_smul,rescale_heat,rescale_heat,rescale_heat,
      physicalHeatVector_add hq,physicalHeatVector_add hq,physicalHeatVector_add hp]
    congr 3
    unfold span
    ring
  rw [← he]
  exact (physicalHeat_apply_eventuallyEq_inner hp D).symm

theorem beam_real (he : ∀ k, a.ω (-k) = a.ω k) (x y : UnitTorus) :
    conj (q.beam hr ht h hu a c x y) = q.beam hr ht h hu a c x y := by
  unfold beam smooth sampler inbound
  have hs := q.scale hr
  have hp : 0 < (q.σ*r)^2/512 := by positivity
  rw [map_smul,map_smul,rescale_heat,rescale_heat,physicalHeatVector_add hp,
    physicalHeatVector_add hp,← inner_unitTorusL2Conjugation,unitTorusL2Conjugation_smul,
    Complex.conj_ofReal,rescale_real ht h hu a he,unitTorusL2Conjugation_physicalHeatVector,
    unitTorusL2Conjugation_physicalHeatVector]

end Aperture
end Critical.Tangent.FreeSum.Weight
end
