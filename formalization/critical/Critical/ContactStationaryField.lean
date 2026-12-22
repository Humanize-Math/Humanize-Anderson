import Critical.ContactRawKernel
import Critical.StayTranslate
import Critical.StayAnchored
import FixedMass.PhysicalCumulantJumpPointwise

/-! A common coupling for all evaluations of the reduced-heat
field. The translation law is preserved by centering. -/
noncomputable section
namespace Critical.Stay.Source.EndpointKernel
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {F : Ω → Edge → ℂ}

def move (z : UnitTorus) (p : Edge) : Edge := (z+p.1,z+p.2)

structure StationaryField (Q : ProbabilityMeasure Ω) (F : Ω → Edge → ℂ) : Prop where
  measured : ∀ p, Measurable (fun ω => F ω p)
  coupling : ∀ z : UnitTorus, ∃ π : Measure (Ω × Ω),
    π.map Prod.fst = (Q : Measure Ω) ∧ π.map Prod.snd = (Q : Measure Ω) ∧
    ∀ᵐ w ∂π, ∀ p, F w.2 (move z p) = F w.1 p

variable (h : StationaryField Q F)
include h

theorem StationaryField.observe (z : UnitTorus) {G H : Ω → ℂ}
    (hg : Measurable G) (hh : Measurable H)
    (he : ∀ x y, (∀ p, F y (move z p) = F x p) → G y = H x) :
    (∫ x, G x ∂(Q : Measure Ω)) = ∫ x, H x ∂(Q : Measure Ω) := by
  obtain ⟨π,hl,hr,ht⟩ := h.coupling z
  exact ((congrArg (fun μ => ∫ x, G x ∂μ) hr.symm).trans
    (integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable)).trans
    ((integral_congr_ae (ht.mono fun w hw => he w.1 w.2 hw)).trans
      ((integral_map measurable_fst.aemeasurable hh.aestronglyMeasurable).symm.trans
        (congrArg (fun μ => ∫ x, H x ∂μ) hl)))

theorem StationaryField.mean (z : UnitTorus) (p : Edge) :
    (∫ ω, F ω (move z p) ∂(Q : Measure Ω)) = ∫ ω, F ω p ∂(Q : Measure Ω) :=
  h.observe z (h.measured _) (h.measured _) (fun _ _ h₁ => h₁ p)

theorem StationaryField.center :
    StationaryField Q (fun ω p => F ω p - ∫ x, F x p ∂(Q : Measure Ω)) := by
  refine ⟨fun p => (h.measured p).sub measurable_const,fun z => ?_⟩
  obtain ⟨π,hl,hr,ht⟩ := h.coupling z
  exact ⟨π,hl,hr,ht.mono fun w hw p => congrArg₂ (· - ·) (hw p) (h.mean z p)⟩

end Critical.Stay.Source.EndpointKernel

namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Stay.Source.EndpointKernel
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
  {c : ℝ} (hc : c ≤ 1/4) (h : Covariant Q y.unsmoothed)
include h

theorem raw_stationary : StationaryField Q (y.rawKernel hc) := by
  refine ⟨y.raw_measurable hc,fun z => ?_⟩
  obtain ⟨π,hl,hr,ht⟩ := h z
  refine ⟨π,hl,hr,?_⟩
  have he (v : UnitTorusL2) :
      y.reserved hc (torusTranslationIsometry z v) = torusTranslationIsometry z (y.reserved hc v) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [repr_shift,reserved,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
      repr_shift,mul_assoc]
  filter_upwards [ht] with w hw
  rintro ⟨x₁,x₂⟩
  simp only [move,rawKernel,physicalHeatSmoothedKernel,← physicalHeatVector_translate,
    ContinuousLinearMap.mul_apply,he,potential,ContinuousLinearMap.smul_apply,hw,← map_smul,
    LinearIsometryEquiv.inner_map_map]

theorem density_stationary : StationaryField Q (y.density Q b hc) := by
  rw [show y.density Q b hc = fun ω p => y.rawKernel hc ω p - y.kernelAverage Q hc p from
    funext fun ω => funext (y.density_eq Q b hc ω)]
  exact (y.raw_stationary Q hc h).center

end Critical.Trajectory.FirstContact.Contact
