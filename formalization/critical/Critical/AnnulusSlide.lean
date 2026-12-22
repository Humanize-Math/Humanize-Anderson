import Critical.AnnulusInputs

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass Critical.Readout TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularSlideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


private def straight (b : s.α) (t : ℝ) := k.line b + t • I a

omit [MeasurableSpace E] in
private theorem straight_lip (b : s.α) :
    LipschitzWith ‖I a‖₊ (straight k b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,straight,straight,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,dist_eq_norm,coe_nnnorm,mul_comm]

omit [MeasurableSpace E] in
private theorem straight_deriv (b : s.α) (t : ℝ) :
    HasDerivAt (straight k b) (I a) t := by
  simpa only [one_smul,id_eq] using (((hasDerivAt_id t).smul_const (I a)).const_add (k.line b))

def Spin.slide (k : Spin s X I a) (g : Inputs μ X W I V C) (c : Elliptic W R K) :
    s.Moves R (Tangent.Region.compressed R g.rate) a where
  line b t := green c.a c.L (V (straight k b t))
  ae := by
    filter_upwards [k.scalar, scalar_ae s g.value] with b hb hv
    filter_upwards [hb,hv] with t ht he
    rw [straight,← ht,he,c.val]
  lip := by
    filter_upwards [k.scalar, scalar_ae s g.value] with b hb hv
    have hh : ∀ᵐ r : ℝ, V (straight k b r) = W (s.sample (b,r)) := by
      filter_upwards [hb,hv] with t ht he
      rw [straight,← ht,he]
    exact ⟨_,c.green_lipschitz (z:=fun r => s.sample (b,r)) (g.lip.comp (straight_lip k b)) hh⟩
  partialD := by
    have h₀ := Measure.ae_ae_of_ae_prod (s.law.quasiMeasurePreserving.ae g.derivative)
    filter_upwards [k.scalar,h₀, scalar_ae s g.value] with b hb hb' hv
    have hh : ∀ᵐ r : ℝ, V (straight k b r) = W (s.sample (b,r)) := by
      filter_upwards [hb,hv] with t ht he
      rw [straight,← ht,he]
    have h₁ := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hb'
    filter_upwards [hb,hh,h₁] with t ht he hd
    refine weak_green (a:=fun r => s.sample (b,r)) (D:=g.grad.D (X (s.sample (b,t))))
      c g.lip (straight_lip k b) hh he (straight_deriv k b t) ?_
    rw [straight,← ht]
    exact hd

def circle (x p q : E) (t : ℝ) := x + (Real.cos t - 1) • p - Real.sin t • q

omit [MeasurableSpace E] in
theorem circle_derivative (x p q : E) (t : ℝ) :
    HasDerivAt (circle x p q) (-(Real.sin t • p + Real.cos t • q)) t := by
  have hh := ((((Real.hasDerivAt_cos t).sub_const 1).smul_const p).const_add x).sub
    ((Real.hasDerivAt_sin t).smul_const q)
  unfold circle
  simpa only [neg_smul,neg_add,sub_eq_add_neg] using hh

omit [MeasurableSpace E] in
theorem circle_lip (x p q : E) :
    LipschitzWith (‖p‖₊ + ‖q‖₊) (circle x p q) := by
  apply lipschitzWith_of_nnnorm_deriv_le
  · intro t
    exact (circle_derivative x p q t).differentiableAt
  intro t
  rw [(circle_derivative x p q t).deriv,nnnorm_neg]
  refine (nnnorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [nnnorm_smul]
    exact mul_le_of_le_one_left (by positivity) (by
      change ‖Real.sin t‖ ≤ (1 : ℝ);rw [Real.norm_eq_abs];exact Real.abs_sin_le_one _)
  rw [nnnorm_smul]
  exact mul_le_of_le_one_left (by positivity) (by
    change ‖Real.cos t‖ ≤ (1 : ℝ);rw [Real.norm_eq_abs];exact Real.abs_cos_le_one _)

end Critical.Tangent.Cylindrical

