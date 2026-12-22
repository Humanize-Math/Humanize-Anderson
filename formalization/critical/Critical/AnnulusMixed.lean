import Critical.AnnulusLine
import FixedMass.PhysicalTerminalConstantCovariance

noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {h : H} {V : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1

namespace Region
variable (s : Region μ Y N V)

theorem local_integrable : Integrable s.y s.ν :=
  ((memLp_two_iff_integrable_sq s.measurable.aestronglyMeasurable).mpr s.second).integrable
    (by norm_num)

include s in
theorem weight (hY : Measurable Y) : Integrable Y μ :=
  (s.law.integrable_comp hY.aestronglyMeasurable).mp (by
    have hi := s.local_integrable.mul_prod (integrable_const (μ:=γ) (1:ℝ))
    refine hi.congr (s.disjoint.mono fun p hp => ?_)
    change s.y p.1 * 1 = Y (s.sample p)
    rw [mul_one]
    exact hp.1.symm)

include s in
theorem mixed (hY : Measurable Y) (hN : Measurable N) : Integrable (fun z => N z * Y z) μ :=
  (s.law.integrable_comp (hN.mul hY).aestronglyMeasurable).mp (by
    have hi := s.local_integrable.mul_prod FixedMass.integrable_id_standardGaussian
    refine hi.congr (s.disjoint.mono fun p hp => ?_)
    change s.y p.1 * p.2 = N (s.sample p) * Y (s.sample p)
    rw [hp.1,hp.2,mul_comm])

def Regular : Prop := Measurable Y ∧ Measurable N ∧ AEStronglyMeasurable V μ ∧
  SeparableSpace (Lp ℝ 2 (s.ρ.prod Turn.arc))

theorem normalized (hr : s.Regular) : Integrable (fun z => |N z| * ‖V z‖) μ := by
  letI := hr.2.2.2
  let v := s.r.primitive (Turn.stamp s.W) s.y
  have hp := s.r.measurable_primitive (Turn.stamp s.W) s.measurable s.second
  have hh : Integrable v s.ν := ((memLp_two_iff_integrable_sq_norm hp).mpr
    (s.r.second (Turn.stamp s.W) (Turn.stamp_norm s.W) s.measurable s.second).1).integrable
      (by norm_num)
  have he := (s.includeLocal.integrable_comp hh).norm.mul_prod
    FixedMass.integrable_id_standardGaussian.abs
  apply (s.law.integrable_comp (hr.2.1.abs.aestronglyMeasurable.mul hr.2.2.1.norm)).mp
  refine he.congr ((s.disjoint.and s.representation).mono fun p h => ?_)
  change ‖s.includeLocal (v p.1)‖ * |p.2| = |N (s.sample p)| * ‖V (s.sample p)‖
  rw [h.1.2,h.2,mul_comm]

end Region
end Critical.Tangent
