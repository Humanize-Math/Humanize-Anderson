import PaperAlignment.EarlierStripTwins

/-! Reconstruct the physical pair of signed kernels and their gain from the operator identity. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripCoherentUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4200000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open scoped ContinuousMap
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local instance earlierStripCoherentVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

variable {L w b δ σ : ℝ} {p : PT}

/-- The two kernels here act on arbitrary boundary operators. In particular
the same kernels work before the velocities on either side are specified. -/
def StripCoupled (hb : 0 < b) (hd : 0 < δ) (p : PT) (r κ D U E : ℝ)
    (F F' : Op → ℂ) :=
  let W := fun (K : PT → ℂ) (T : Op) => ∫ z, K z * Reading.shortReport hb hd T z ∂ν₂
  ∃ K K' : PT → ℂ,
    StripKernel p r κ (3*D) K ∧ StripKernel p r κ D K' ∧
    StripKernel p r κ (2*D*U) (K-K') ∧
    (∀ T : Op, ‖F T - W K T‖ ≤ 3*E*‖T‖) ∧
    (∀ T' : Op, ‖F' T' - W K' T'‖ ≤ E*‖T'‖)

theorem strip_coherent {U : ℝ} {hb : 0 < b} {hd : 0 < δ} {F F' : Op → ℂ} {K₁ K₂ K₃ : PT → ℂ}
    (hu : U ≤ 1) (hD : 0 ≤ D) (hF : F 0 = 0) (hF' : F' 0 = 0)
    (h₁ : StripKernel p r κ (D*U) K₁) (h₂ : StripKernel p r κ (D*U) K₂) (h₃ : StripKernel p r κ D K₃)
    (h : let W := fun (K : PT → ℂ) (T : Op) => ∫ z, K z * Reading.shortReport hb hd T z ∂ν₂
         ∀ T T' : Op, ‖F T - F' T' - (W K₁ T + W K₂ T + W K₃ (T-T'))‖ ≤ 2*(E*‖T‖) + E*‖T-T'‖) :
    StripCoupled hb hd p r κ D U E F F' := by
  let W := fun (K : PT → ℂ) (T : Op) => ∫ z, K z * Reading.shortReport hb hd T z ∂ν₂
  have hc : StripKernel p r κ (2*D*U) (K₁+K₂) := by
    refine ⟨h₁.1.add h₂.1,?_⟩
    intro u
    refine (norm_add_le _ _).trans ((add_le_add (h₁.2 u) (h₂.2 u)).trans_eq ?_)
    unfold stripEnvelope
    ring
  have hc' : StripKernel p r κ (3*D) (K₁+K₂+K₃) := by
    refine ⟨hc.1.add h₃.1,?_⟩
    intro u
    refine (norm_add_le _ _).trans ((add_le_add (hc.2 u) (h₃.2 u)).trans ?_)
    unfold stripEnvelope
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_of_le_one_right hD hu]) (Real.exp_pos _).le
  refine ⟨K₁+K₂+K₃,K₃,hc',h₃,by rw [add_sub_cancel_right];exact hc,?_,?_⟩
  · intro T
    have hc₀ : Continuous (Reading.shortReport hb hd T) :=
      continuous_const.mul (continuous_physicalHeatSmoothedKernel (mul_pos hd hb) T)
    have hI {K : PT → ℂ} (hK : Integrable K ν₂) : Integrable (fun z => K z * Reading.shortReport hb hd T z) ν₂ := by
      obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc₀.continuousOn
      refine (hK.norm.mul_const C).mono' (hK.aestronglyMeasurable.mul hc₀.aestronglyMeasurable) ?_
      filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC z (Set.mem_univ _)) (norm_nonneg _)
    have he : W (K₁+K₂+K₃) T = W K₁ T + W K₂ T + W K₃ T := by
      unfold W
      rw [←integral_add (hI h₁.1) (hI h₂.1)]
      simp only [Pi.add_apply,add_mul]
      exact integral_add ((hI h₁.1).add (hI h₂.1)) (hI h₃.1)
    change ‖F T - W (K₁+K₂+K₃) T‖ ≤ _
    rw [he]
    have hh := h T 0
    rw [hF',sub_zero,sub_zero] at hh
    exact hh.trans_eq (by ring)
  intro T
  have hh := h 0 T
  have hz (K : PT → ℂ) : W K 0 = 0 := by
    simp only [W,Reading.shortReport,physicalHeatSmoothedKernel,ContinuousLinearMap.zero_apply,
      inner_zero_right,mul_zero,integral_zero]
  have hn : W K₃ (-T) = - W K₃ T := by
    simp only [W,Reading.shortReport,physicalHeatSmoothedKernel,ContinuousLinearMap.neg_apply,
      inner_neg_right,mul_neg,integral_neg]
  change ‖F 0 - F' T - (W K₁ 0 + W K₂ 0 + W K₃ (0-T))‖ ≤ _ at hh
  rw [hF,zero_sub,hz,hz,zero_add,zero_add,zero_sub,hn,neg_sub_neg,norm_sub_rev,
    norm_zero,mul_zero,mul_zero,zero_add,norm_neg] at hh
  exact hh

#print axioms strip_coherent

end Gauge.Board
end Critical.Shield.Method.Vary
end
