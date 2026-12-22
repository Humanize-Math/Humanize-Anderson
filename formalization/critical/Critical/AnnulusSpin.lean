import Critical.AnnulusSlide

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass Critical.Readout TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularSpinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → Operator} {C : ℝ≥0} {z : E}


open Shield.Method.Vary.Lens.Annular

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H}
    {X : Ω → E} {W R : Ω → Operator} {K : ℝ} {I : H →L[ℝ] E}
    {s : Tangent.Region μ Y N U}
open Shield.Method.Vary
open ProbabilityTheory
local notation "γ" => gaussianReal 0 1

variable [MeasurableSpace E] (g : Inputs μ X W I V C) (k : Spin s X I a) (c : Elliptic W R K)

variable [BorelSpace E] [SecondCountableTopology E]
namespace Spin



def tangent (t : ℝ) (p : s.α × s.X) := g.grad.D (X (s.sample (p.1,t))) (k.fresh p.2)
def shifted (t : ℝ) (p : s.α × s.X) :=
  Gauge.Shot.MotionData.sandwich (R (s.sample (p.1,t))) (tangent g k t p)

include c in
theorem measured (hr : StronglyMeasurable R) (t : ℝ) :
    StronglyMeasurable (shifted (R:=R) g k t) := by
  let f (p : s.α × s.X) := s.sample (p.1,t)
  have hf : Measurable f := s.law.measurable.comp (measurable_fst.prodMk measurable_const)
  refine sandwich_strong (T:=tangent g k t) ?_ (hr.comp_measurable hf)
    (fun p => c.compact (f p))
  intro x
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  exact ((g.measured_variation x).comp
    ((k.measurable.measurable.comp measurable_snd).prodMk hf)).stronglyMeasurable

include c in
theorem finite (hr : StronglyMeasurable R) (t : ℝ) :
    Integrable (fun p => ‖shifted (R:=R) g k t p‖^2) (s.ν.prod s.ρ) := by
  have he : Integrable (fun p : s.α × s.X => ‖k.fresh p.2‖^2) (s.ν.prod s.ρ) := by
    simpa only [one_mul] using (integrable_const (μ:=s.ν) (1:ℝ)).mul_prod k.square
  refine (he.const_mul ((K^2*(C:ℝ))^2)).mono'
    (((measured g k c hr t).norm.pow 2).aestronglyMeasurable) ?_
  filter_upwards with p
  let z := s.sample (p.1,t)
  have hu : ‖tangent g k t p‖ ≤ C * ‖k.fresh p.2‖ :=
    ((g.grad.D (X z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (g.grad.bound _) (norm_nonneg _))
  have hh : ‖shifted (R:=R) g k t p‖ ≤ K^2*(C:ℝ)*‖k.fresh p.2‖ := by
    rw [mul_assoc]
    exact ((Gauge.Shot.MotionData.sandwich (R z)).le_opNorm _).trans
      (mul_le_mul ((Gauge.Shot.MotionData.sandwich_bound _).trans
        (pow_le_pow_left₀ (norm_nonneg _) (c.upper z) 2)) hu (norm_nonneg _) (sq_nonneg _))
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hh 2

omit [BorelSpace E] [SecondCountableTopology E] in
theorem gaussian_shift (t : ℝ) (b : s.α) (ℓ : Operator →L[ℝ] ℝ) :
    ∀ᵐ x ∂s.ρ,
      s.W.evaluate (((ℓ.comp (Tangent.Region.compressed R g.rate
        (s.sample (b,t)))).comp s.includeLocal).adjoint 1) x = ℓ (shifted (R:=R) g k t (b,x)) :=
  k.gaussian ((ℓ.comp (Gauge.Shot.MotionData.sandwich (R (s.sample (b,t))))).comp
    (g.grad.D (X (s.sample (b,t)))))

end Spin
end Critical.Tangent.Cylindrical

