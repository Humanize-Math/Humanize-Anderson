import Critical.CollarZone

/-! Local energy defects are unchanged by commuting multipliers or
by a self-adjoint perturbation supported off the collar. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
namespace Zone
variable (d : Zone A P t C)

def Consistent (B : Readout.Hamiltonian) : Prop :=
  ∀ u : UnitTorusDomain,
    ⟪B (d.cut u),(d.cut u:UnitTorusL2)⟫_ℂ - ⟪B u,(d.cut (d.cut u):UnitTorusL2)⟫_ℂ =
    ⟪A (d.cut u),(d.cut u:UnitTorusL2)⟫_ℂ - ⟪A u,(d.cut (d.cut u):UnitTorusL2)⟫_ℂ

def change (h : d.Consistent B) : Zone B P t C where
  cut := d.cut
  bound := d.bound
  twice := d.twice
  ims u := by
    have he := congrArg Complex.re (h u)
    simp only [Complex.sub_re] at he
    have hh := d.ims u
    unfold energy at hh ⊢
    linarith only [hh,congrArg (t * ·) he]

def Square : Prop :=
  ∀ u : UnitTorusDomain, ⟪(u:UnitTorusL2),(d.cut (d.cut u):UnitTorusL2)⟫_ℂ =
    ⟪(d.cut u:UnitTorusL2),(d.cut u:UnitTorusL2)⟫_ℂ

def Compatible : Prop :=
  ∀ u : UnitTorusDomain, ⟪P u,P (d.cut (d.cut u))⟫_ℂ = ⟪P (d.cut u),P (d.cut u)⟫_ℂ

variable {Z : Type} [MeasurableSpace Z] (b c : Sample Z) (ω : Z)

theorem scalar (he : d.Square) (ha : b.A ω = A) (σ : ℝ) :
    d.Consistent (base b ω σ) := by
  intro u
  simp only [base,ha,LinearMap.sub_apply,LinearMap.smul_apply,Submodule.subtype_apply,
    inner_sub_left,inner_smul_left,he u]
  ring

theorem same (ha : c.A ω = A) (hb : ∀ u, b.A ω (d.cut u) = c.A ω (d.cut u)) :
    d.Consistent (b.A ω) := by
  intro u
  subst A
  rw [hb,b.symmetric ω u,c.symmetric ω u,hb]

theorem translated (he : d.Square) (hp : d.Compatible) (ha : c.A ω = A)
    (hb : ∀ u, b.A ω (d.cut u) = c.A ω (d.cut u)) (a σ x : ℝ) :
    d.Consistent (pencil b ω P a σ x) := by
  intro u
  rw [← d.same b c ω ha hb u]
  simp only [pencil,base,shift,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,inner_add_left,inner_sub_left,
    inner_smul_left,ContinuousLinearMap.adjoint_inner_left,he u,hp u]
  ring

end Zone
end Critical.Collar
