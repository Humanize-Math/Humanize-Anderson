import Critical.AnnulusWeakGreen

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass Critical.Readout TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularInputsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- The measured source, a deterministic operator-valued function of that
source, and the smoothing map from Cameron--Martin coordinates. -/
structure Inputs (μ : Measure Ω) (X : Ω → E) (W : Ω → Operator) (I : H →L[ℝ] E)
    (V : E → Operator) (C : ℝ≥0) [MeasurableSpace E] where
  measured : Measurable X
  lip : LipschitzWith C V
  value : ∀ᵐ z ∂μ, V (X z) = W z
  grad : Variation (μ.map X) V C

variable [MeasurableSpace E]
  (g : Inputs μ X W I V C)

def Inputs.rate (z : Ω) := (g.grad.D (X z)).comp I

theorem Inputs.derivative :
    ∀ᵐ z ∂μ, Derivative V (X z) (g.grad.D (X z)) :=
  (show MeasurePreserving X μ (μ.map X) from ⟨g.measured,rfl⟩).quasiMeasurePreserving.ae
    g.grad.derivative

theorem Inputs.measured_rate (u : H) (x : UnitTorusL2) :
    StronglyMeasurable (fun z => g.rate z u x) :=
  (g.grad.measured (I u) x).comp_measurable g.measured

theorem Inputs.rate_bound (z : Ω) : ‖g.rate z‖ ≤ C * ‖I‖ :=
  ((g.grad.D _).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_right (g.grad.bound _) (norm_nonneg _))

variable [BorelSpace E] [SecondCountableTopology E]

theorem Inputs.measured_variation (x : UnitTorusL2) :
    Measurable (Function.uncurry (fun u z => g.grad.D (X z) u x)) := by
  refine measurable_uncurry_of_continuous_of_measurable ?_ (fun u =>
    ((g.grad.measured u x).comp_measurable g.measured).measurable)
  intro z
  exact ((g.grad.D (X z)).continuous.clm_apply continuous_const)

/-- Angles act on the two Gaussian copies. The observed part of the
source is an affine function of the selected single coordinate. -/
structure Spin (s : Tangent.Region μ Y N U) (X : Ω → E) (I : H →L[ℝ] E) (a : H) where
  line : s.α → E
  scalar : ∀ᵐ b ∂s.ν, ∀ᵐ t : ℝ, X (s.sample (b,t)) = line b + t • I a
  localPart : s.α → E
  fresh : s.X → E
  measurable : StronglyMeasurable fresh
  square : Integrable (fun x => ‖fresh x‖^2) s.ρ
  gaussian : ∀ ℓ : E →L[ℝ] ℝ, ∀ᵐ x ∂s.ρ,
    s.W.evaluate (((ℓ.comp I).comp s.includeLocal).adjoint 1) x = ℓ (fresh x)
  turn : ∀ᵐ t ∂γ, ∀ᵐ p ∂s.ν.prod s.ρ,
    X (s.sample ((s.r.mix Turn.stop p).1,t)) =
      X (s.sample (p.1,t)) + (Real.cos Turn.stop - 1) • localPart p.1 -
        Real.sin Turn.stop • fresh p.2 ∧
    ∀ᵐ u : ℝ,
      X (s.sample ((s.r.mix u p).1,t)) = X (s.sample (p.1,t)) +
        (Real.cos u - 1) • localPart p.1 - Real.sin u • fresh p.2 ∧
      fresh (s.r.mix u p).2 = Real.sin u • localPart p.1 + Real.cos u • fresh p.2

omit [BorelSpace E] [SecondCountableTopology E] in
theorem spin_ae {P : Ω → Prop} (s : Tangent.Region μ Y N U) (hp : ∀ᵐ z ∂μ, P z) :
    ∀ᵐ t ∂γ, ∀ᵐ p ∂s.ν.prod s.ρ, ∀ᵐ u : ℝ, P (s.sample ((s.r.mix u p).1,t)) := by
  classical
  obtain ⟨S,hs,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have he : ∀ᵐ z ∂μ, z ∉ S := by rw [ae_iff];simpa using h₀
  have hh : ∀ᵐ t ∂γ, ∀ᵐ p ∂s.ν.prod s.ρ, (s.sample (p.1,t)) ∉ S := by
    have hu := Measure.ae_ae_of_ae_prod (s.law.quasiMeasurePreserving.ae he)
    have ht := (Measure.ae_ae_comm (p:=fun b t => s.sample (b,t) ∉ S) (s.law.measurable hm.compl)).mp hu
    filter_upwards [ht] with t ht
    exact Measure.quasiMeasurePreserving_fst.ae ht
  filter_upwards [hh] with t ht
  have hM : MeasurableSet {q : (s.α × s.X) × ℝ |
      s.sample ((s.r.mix q.2 q.1).1,t) ∉ S} :=
    (s.law.measurable.comp (s.r.joint.fst.prodMk measurable_const)) hm.compl
  refine ((Measure.ae_ae_comm hM).mpr (.of_forall fun u =>
    (s.r.law u).quasiMeasurePreserving.ae ht)).mono fun _ hz => hz.mono ?_
  intro u hu
  by_contra hn
  exact hu (hs hn)


omit [BorelSpace E] [SecondCountableTopology E] in
theorem scalar_ae {P : Ω → Prop} (s : Tangent.Region μ Y N U) (hp : ∀ᵐ z ∂μ, P z) :
    ∀ᵐ b ∂s.ν, ∀ᵐ t : ℝ, P (s.sample (b,t)) :=
  (Measure.ae_ae_of_ae_prod (s.law.quasiMeasurePreserving.ae hp)).mono fun _ hz =>
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hz

omit [BorelSpace E] [SecondCountableTopology E] in
theorem terminal_ae {P : Ω → Prop} (s : Tangent.Region μ Y N U) (hp : ∀ᵐ z ∂μ, P z) :
    ∀ᵐ t ∂γ, ∀ᵐ p ∂s.ν.prod s.ρ, P (s.sample (p.1,t)) ∧
      P (s.sample ((s.r.mix Turn.stop p).1,t)) := by
  classical
  obtain ⟨S,hs,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have he : ∀ᵐ z ∂μ, z ∉ S := by rw [ae_iff];simpa using h₀
  have hu := Measure.ae_ae_of_ae_prod (s.law.quasiMeasurePreserving.ae he)
  have ht := (Measure.ae_ae_comm (p:=fun b t => s.sample (b,t) ∉ S) (s.law.measurable hm.compl)).mp hu
  filter_upwards [ht] with t ht
  have hh : ∀ᵐ p ∂s.ν.prod s.ρ, P (s.sample (p.1,t)) := by
    have hl : ∀ᵐ b ∂s.ν, P (s.sample (b,t)) := ht.mono fun b hb => by
      by_contra hn
      exact hb (hs hn)
    exact Measure.quasiMeasurePreserving_fst.ae hl
  exact hh.and ((s.r.law Turn.stop).quasiMeasurePreserving.ae hh)

end Critical.Tangent.Cylindrical

