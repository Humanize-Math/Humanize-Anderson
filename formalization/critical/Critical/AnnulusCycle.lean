import Critical.AnnulusSpin

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass Critical.Readout TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularOrbitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



include k c in
theorem cycle (hr : StronglyMeasurable R) :
    ∀ᵐ t ∂γ, Nonempty (s.Flow R (Tangent.Region.compressed R g.rate) t) := by
  filter_upwards [k.turn,spin_ae s g.derivative,spin_ae s g.value,terminal_ae s g.value] with t ht ht' h₁ h₂
  refine ⟨⟨shifted g k t, measured g k c hr t,finite g k c hr t,
    .of_forall fun b ℓ => gaussian_shift g k t b ℓ,?_⟩⟩
  filter_upwards [ht,ht',h₁,h₂] with p hp hp' h₃ h₄
  let r := circle (X (s.sample (p.1,t))) (k.localPart p.1) (k.fresh p.2)
  let z (u) := s.sample ((s.r.mix u p).1,t)
  have he : ∀ᵐ u : ℝ, V (r u) = W (z u) := (hp.2.and h₃).mono fun u hu =>
    (congrArg V hu.1.1.symm).trans hu.2
  have hl := c.green_lipschitz (V:=fun u => V (r u))
    (g.lip.comp (circle_lip _ _ _)) he
  refine ⟨fun u => green c.a c.L (V (r u)),?_,?_,hl.continuous,⟨_,hl.lipschitzOnWith⟩,?_⟩
  · have hh : r 0 = X (s.sample (p.1,t)) := by simp [r,circle]
    simp only [hh,h₄.1,c.val]
  · have hh : r Turn.stop = X (z Turn.stop) := hp.1.symm
    simp only [hh,h₄.2,c.val,z]
  filter_upwards [hp.2,hp',he] with u hu hd hh
  refine ⟨by rw [hh,c.val],?_⟩
  have hx : r u = X (z u) := hu.1.symm
  have ha : HasDerivAt r (-(k.fresh (s.r.mix u p).2)) u := by
    rw [hu.2]
    exact circle_derivative _ _ _ _
  have hv := weak_green (f:=r) (D:=g.grad.D (X (z u))) c g.lip
    (circle_lip _ _ _) he hh ha (by rw [hx];exact hd)
  rw [map_neg,map_neg] at hv
  exact hv

end Spin
end Critical.Tangent.Cylindrical

