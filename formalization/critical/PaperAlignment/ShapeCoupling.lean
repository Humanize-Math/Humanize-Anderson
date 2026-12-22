import Critical.KernelFamily
import PaperAlignment.FiniteScaling

/-! Exact microscopic coupling of the dilated and original mollifiers.
The two samples are chosen independently as continuous versions of the same
field. Equality on a countable dense set removes the exceptional set in space. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

open TwoLoop.Return.FinitePart
variable {a : ℝ} (ha : 0 < a) {i j : Cutoff}

theorem scaled_noise (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hε : j.ε = i.ε * a) :
    (scaled φ ha).sample W i.ε =ᵐ[(P : Measure Ω)] φ.sample W j.ε := by
  let ψ := scaled φ ha
  have he : realMollifierDilation4 i.ε ψ.φ = realMollifierDilation4 j.ε φ.φ := by
    rw [hε]
    funext x
    simp only [ψ,scaled,realMollifierDilation4,smul_smul,mul_pow,mul_inv_rev,inv_pow]
    rw [mul_comm a⁻¹ i.ε⁻¹]
    ring
  have hv (x : UnitTorus) :
      ∀ᵐ ω ∂(P : Measure Ω), ψ.sample W i.ε ω x = φ.sample W j.ε ω x := by
    have hh : microscopicNoiseTest i.positive ψ.radius_nonneg ψ.smooth.continuous.measurable
        ψ.support ψ.bounded x = microscopicNoiseTest j.positive φ.radius_nonneg
        φ.smooth.continuous.measurable φ.support φ.bounded x := by
      apply Lp.ext
      refine (microscopicNoiseTest_coe i.positive ψ.radius_nonneg ψ.smooth.continuous.measurable
        ψ.support ψ.bounded x).trans ?_
      rw [he]
      exact (microscopicNoiseTest_coe j.positive φ.radius_nonneg φ.smooth.continuous.measurable
        φ.support φ.bounded x).symm
    have hl := ψ.sample_ae W i.positive x
    rw [hh] at hl
    exact hl.trans (φ.sample_ae W j.positive x).symm
  obtain ⟨s,hs,hd⟩ := TopologicalSpace.exists_countable_dense UnitTorus
  haveI := hs.to_subtype
  filter_upwards [ae_all_iff.mpr (fun x : s => hv x)] with ω hω
  apply ContinuousMap.ext
  have heq : Set.EqOn (ψ.sample W i.ε ω) (φ.sample W j.ε ω) s :=
    fun x hx => hω ⟨x,hx⟩
  exact fun x => heq.closure (ψ.sample W i.ε ω).continuous
    (φ.sample W j.ε ω).continuous (hd x)

theorem scaled_physical (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hε : j.ε = i.ε * a) (hg : coupling i.strength i.ε = coupling j.strength j.ε) :
    physicalLaw (scaled φ ha) W i = physicalLaw φ W j := by
  funext c
  apply ProbabilityMeasure.toMeasure_injective
  rw [physicalLaw,physicalLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  filter_upwards [scaled_noise ha φ W hε] with ω hω
  simp only [kernel,inverse,fixedMassInverseVersion,fixedMassFactor,fixedMassPerturbation,hg,hω]

end Critical.Shape
