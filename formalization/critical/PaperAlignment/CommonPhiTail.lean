import PaperAlignment.CommonPhiProduct

/-! Marginal Laplace transforms of the actual lifted heat measure.
Uniform estimates use only the upper bound on the four diagonal entries. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}

namespace Basis
variable (b : Basis G) (hσ : 0 < σ)

theorem one_laplace (u : ℝ) :
    (∫ x, Real.exp (u*x) ∂gaussianReal 0 (⟨2*σ,by positivity⟩ : ℝ≥0)) =
      Real.exp (σ*u^2) := by
  let μ := gaussianReal 0 (⟨2*σ,by positivity⟩ : ℝ≥0)
  have he : μ.map (fun x => x) = gaussianReal 0 (⟨2*σ,by positivity⟩ : ℝ≥0) := Measure.map_id
  have hh := mgf_gaussianReal he u
  simpa only [mgf,μ,NNReal.coe_mk,zero_mul,zero_add,show 2*σ*u^2/2 = σ*u^2 by ring] using hh

theorem laplace (j : Fin 4) (u : ℝ) :
    mgf (fun x : X => x j) (b.law hσ) u = Real.exp (σ*u^2*G j j) := by
  let F (i : b.I) (z : ℝ) := Real.exp (u*b.v i j*z)
  have he (z : b.I → ℝ) : Real.exp (u*b.draw z j) = ∏ i, F i (z i) := by
    unfold F draw
    rw [← Real.exp_sum,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [mgf,law,integral_map b.draw_continuous.measurable.aemeasurable
    (show Continuous (fun x : X => Real.exp (u*x j)) by fun_prop).aestronglyMeasurable]
  simp_rw [he]
  rw [b.expectation hσ F]
  simp_rw [F,one_laplace hσ,mul_pow,← Real.exp_sum,← Finset.mul_sum,b.diagonal]
  ring_nf

theorem tail (hG : matrixCube G (1/8)) {R : ℝ} (hR : 0 < R) (j : Fin 4) :
    (b.law hσ).real {x | R < ‖x j‖} ≤ 2*Real.exp (-(R^2)/(8*σ)) := by
  have ht (u : ℝ) : Integrable (fun x : X => Real.exp (u*x j)) (b.law hσ) := by
    by_contra hn
    have hz : mgf (fun x : X => x j) (b.law hσ) u = 0 := integral_undef hn
    rw [b.laplace] at hz
    exact (Real.exp_pos _).ne' hz
  let u := R/(4*σ)
  have hu : 0 ≤ u := by unfold u; positivity
  have h₁ := measure_ge_le_exp_mul_mgf R hu (ht u)
  have h₂ := measure_le_le_exp_mul_mgf (-R) (neg_nonpos.mpr hu) (ht (-u))
  rw [b.laplace,← Real.exp_add] at h₁ h₂
  have hh : {x : X | R < ‖x j‖} ⊆ {x | R ≤ x j} ∪ {x | x j ≤ -R} := by
    intro x hx
    rw [Set.mem_setOf,Real.norm_eq_abs,lt_abs] at hx
    exact hx.imp (fun h => h.le) (fun h => show x j ≤ -R by linarith)
  have ha := (abs_le.mp (hG j j)).2
  rw [Matrix.one_apply_eq] at ha
  have hp := mul_le_mul_of_nonneg_left (by linarith only [ha] : G j j ≤ 2)
    (show 0 ≤ σ*u^2 by positivity)
  have hd : -u*R+σ*u^2*2 = -(R^2)/(8*σ) := by unfold u;field_simp;ring
  refine (measureReal_mono hh).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans ?_))
  rw [two_mul]
  exact add_le_add (Real.exp_le_exp.mpr (by linarith only [hp,hd]))
    (Real.exp_le_exp.mpr (by linarith only [hp,hd]))

#print axioms tail
end Basis
end Critical.Shield.Prescribed.Phi
