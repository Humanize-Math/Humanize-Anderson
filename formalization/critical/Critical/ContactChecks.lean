import Critical.ContactNormalized
import Critical.ContactAnchoring

/-! Spatial checks on two explicit kernels of the same inverse.
The second and fourth correlations use a little less heat. The
large-value estimate uses the full physical heat. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)

open Stay.Source.EndpointKernel

structure SpatialChecks (y : Contact Ω δ) (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
    (g K : ℝ) where
  c : ℝ
  pos : 0 < c
  upper : c ≤ 1/4
  L : ℝ
  D : ℝ
  nonneg : 0 ≤ L
  large : 1 ≤ D
  dominates : L^2 ≤ D
  allowance : 4*(fourthCost D c*greenCost c+1) ≤ K
  contact : 2*(4+L*greenCost c)*g^2 ≤ |(y.mean Q 0 0).re|
  covariance : (∫ z, ‖cov Q (y.density Q b upper) z‖ ∂endpointVolume.prod endpointVolume) ≤
    L*g^2*y.S^2
  connected : (∫ z, ‖truncated Q (y.density Q b upper) z‖
      ∂(endpointVolume.prod endpointVolume).prod (endpointVolume.prod endpointVolume)) ≤
      D*g^(63/16:ℝ)*y.S^6
  rows : Source.Envelope Q (y.density Q b (by norm_num : (0:ℝ) ≤ 1/4)) g K

variable {y Q b} {g K : ℝ}

theorem SpatialChecks.interior (h : y.SpatialChecks Q b g K) (hg : 0 < g)
    (ha : y.a = matrixHeat b.G b.cube) (hs : b.SmoothMean g K) :
    Nonempty (InteriorKernels b g K) := by
  let hc : (0:ℝ) ≤ 1/4 := by norm_num
  obtain ⟨D,hd,hk⟩ := y.density_bound Q b hc
  have hm := y.measured_density Q b hc
  refine ⟨⟨h.c,h.L,h.D,h.pos,h.nonneg,h.large,h.dominates,h.allowance,?_,hs,
    y.anchored Q b h.upper ha h.covariance h.connected,
    h.rows.build hg b hm hd hk (y.spatial Q b),h.rows.control hg b hm hd hk (y.spatial Q b)⟩⟩
  rw [y.scalar_entry Q b ha]
  exact h.contact

end Critical.Trajectory.FirstContact.Contact
