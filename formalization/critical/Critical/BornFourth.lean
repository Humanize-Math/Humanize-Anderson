import Critical.BornLinear

/-! Fourth moment estimate for the linear responses, uniform
over the Fourier dimension. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance gaussianFourthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem mixed_sq (v w : RealTorusL2) (z : Ω) :
    ‖mixed W v w z‖^2 = W.evaluate v z ^ 2 + W.evaluate w z ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [mixed,mix,lift,sq]

theorem test_square (v : RealTorusL2) :
    Integrable (fun z => W.evaluate v z ^ 2) μ := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    chaos_two W (chaos_linear W v)

variable {W}

theorem LinearTest.four (h : LinearTest W X) :
    Integrable (fun z => ‖X z‖^2) μ ∧ Integrable (fun z => (‖X z‖^2)^2) μ ∧
    (∫ z, (‖X z‖^2)^2 ∂μ) ≤ 6*(∫ z, ‖X z‖^2 ∂μ)^2 := by
  obtain ⟨v,w,he⟩ := h
  have hc : mixed W v w ∈ chaos W :=
    (chaos W).add_mem (chaos_linear W v) ((chaos W).smul_mem Complex.I (chaos_linear W w))
  have hr := chaos_integrable W v hc
  have hi := chaos_integrable W w hc
  let Y := mixed W v w
  have hh : (fun z => (‖Y z‖^2)^2) =
      fun z => W.evaluate v z^2*‖Y z‖^2 + W.evaluate w z^2*‖Y z‖^2 := by
    funext z
    rw [sq (‖Y z‖^2),← add_mul,mixed_sq]
  have eq := he.fun_comp (fun a : ℂ => ‖a‖^2)
  have eq' := he.fun_comp (fun a : ℂ => (‖a‖^2)^2)
  simp only [Function.comp_def] at eq eq'
  refine ⟨(chaos_two W hc).congr eq.symm,?_,?_⟩
  · have hh' : Integrable (fun z => (‖Y z‖^2)^2) μ := by rw [hh];exact hr.add hi
    exact hh'.congr eq'.symm
  rw [integral_congr_ae eq',integral_congr_ae eq]
  change (∫ z, (‖Y z‖^2)^2 ∂μ) ≤ _
  rw [hh,integral_add hr hi]
  refine (add_le_add (chaos_bound W v hc) (chaos_bound W w hc)).trans_eq ?_
  rw [← add_mul,← mul_add,← integral_add (test_square W v) (test_square W w)]
  simp_rw [← mixed_sq]
  ring

end Critical.Trajectory.FirstContact.Outer
