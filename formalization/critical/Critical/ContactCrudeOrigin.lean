import Critical.ContactCrudeOrder
import Critical.ContactBridgePrice

/-! The same single-slot exponent suffices for both uses of the
centered field. At the reduced heat time it pays for the fourth
moment through spatial clustering. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Stay.Source.EndpointKernel Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {c g δ B κ : ℝ}

def ReducedPoint (y : Contact Ω δ) (Q : ProbabilityMeasure Ω) (hc : c ≤ 1/4) (g : ℝ) : Prop :=
  ∀ x, (∫ ω, ‖y.originDensity Q hc ω (0,x)‖^58 ∂(Q : Measure Ω))
    ≤ (Source.factor g*g/(Real.sqrt y.S)^4)^58

theorem reduced_four (hk : 0 < κ) (hB : 0 ≤ B) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ {δ c : ℝ} (y : Contact Ω δ) (_b : Source Q y.d y.S)
      (hc : c ≤ 1/4), Covariant Q y.unsmoothed → y.ReducedPoint Q hc g →
      Clusters Q (y.originDensity Q hc) (Real.sqrt y.S) κ B →
      connectedPrice Q (y.originDensity Q hc) ≤ g^(63/16:ℝ)*y.S^6 := by
  filter_upwards [connected_small (Q := Q) hk hB,self_mem_nhdsWithin] with g he hg
  change 0 < g at hg
  intro δ c y b hc h hm ho
  have hs := y.density_stationary Q b hc h
  obtain ⟨D,_,hd⟩ := y.density_bound Q b hc
  rw [y.origin_eq Q b hc] at hs hd
  have hv : FourthAt Q (y.originDensity Q hc) (Source.factor g*g/(Real.sqrt y.S)^4) :=
    fourth_of_point (by unfold Source.factor; have := y.positive; positivity) hs hd hm
  have ht := he (Real.sqrt_pos.mpr y.positive) hv ho
  rwa [Real.sq_sqrt y.positive.le] at ht

end Critical.Trajectory.FirstContact.Contact
