import Critical.BornFourth

/-! A nonnegative density with a small second moment multiplies a
linear response at a cost independent of its dependence on the noise. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance linearWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward
variable {X Y : Ω → ℂ}


variable {W} {D : Ω → ℝ}

theorem LinearTest.weight (h : LinearTest W X) (ha : 0 ≤ a)
    (hd : Measurable D) (hn : ∀ z, 0 ≤ D z)
    (hi : Integrable (fun z => D z^2) μ) (hc : (∫ z, D z^2 ∂μ) ≤ a^2) :
    Integrable (fun z => D z*‖X z‖^2) μ ∧
    (∫ z, D z*‖X z‖^2 ∂μ) ≤ 3*a*(∫ z, ‖X z‖^2 ∂μ) := by
  obtain ⟨hm,hk,hb⟩ := h.four
  have hu := (memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mpr hi
  have hv := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hk
  refine ⟨hu.integrable_mul hv,?_⟩
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := D) (g := fun z => ‖X z‖^2) (.of_forall hn) (.of_forall fun _ => sq_nonneg _)
    (by simpa using hu) (by simpa using hv)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hs
  have hp : 0 ≤ ∫ z, ‖X z‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine hs.trans ((mul_le_mul (Real.sqrt_le_iff.mpr ⟨ha,hc⟩)
    (show Real.sqrt (∫ z, (‖X z‖^2)^2 ∂μ) ≤ 3*(∫ z, ‖X z‖^2 ∂μ) from ?_)
    (Real.sqrt_nonneg _) ha).trans_eq (by ring))
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by
    linarith only [hb,sq_nonneg (∫ z, ‖X z‖^2 ∂μ)]⟩

end Critical.Trajectory.FirstContact.Outer
