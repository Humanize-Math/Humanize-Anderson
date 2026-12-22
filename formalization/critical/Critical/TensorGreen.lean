import Critical.TensorBase
import FixedMass.ScreeningMultiplication

/-!
# Measurable shifted resolvent for an elliptic principal operator

The relative estimate on D gives a bounded map from the reference
Green coordinates to the free Green coordinates. This allows the
fixed-mass measurable finite-rank approximation to be used also for
the anisotropic principal operator. The random multiplication operators
are only required to be measurable on each vector.
-/

noncomputable section
namespace Critical.Modes.Sample
open PAM4D FixedMass Readout MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type*} [MeasurableSpace Z]

/-- Factor the fixed reference inverse on the right of the free Green map. -/
private theorem free_factor (a : Kinetic) : ∃ B : Operator, a.G = bareGreen 1 zero_lt_one * B := by
  let L : UnitTorusL2 →ₗ[ℂ] UnitTorusDomain :=
    a.G.toLinearMap.codRestrict UnitTorusDomain a.inv.inDomain
  let J := (bareDomainOperator 1).comp L
  have ha (u : UnitTorusL2) : a.D (L u) = u := a.inv.apply_inverse u
  have hb (u : UnitTorusL2) : ‖J u‖ ≤ 2*‖u‖ := by
    have hh := a.near (L u)
    have he := norm_sub_norm_le (torusFreeGenerator 1 (L u)) (a.D (L u))
    rw [norm_sub_rev,ha] at he
    rw [ha] at hh
    have hf : bareDomainOperator 1 = torusFreeGenerator 1 := by simp [bareDomainOperator]
    rw [show J u = bareDomainOperator 1 (L u) from rfl,hf]
    linarith only [hh,he]
  refine ⟨J.mkContinuous 2 hb,?_⟩
  ext u : 1
  exact ((bareGreen_isDomainInverse 1 zero_lt_one).inverse_apply (L u)).symm

/-- Normalize the random factor before finite-rank approximation. This
removes any requirement of a uniform bound across the samples. -/
private theorem measurable_product (a : Kinetic) (W : Z → Operator)
    (hw : ∀ u, Measurable (fun z => W z u)) :
    Measurable (fun z => W z * a.G) := by
  let c (z : Z) := 1+‖W z‖
  let U (z : Z) : Operator := (c z:ℂ)⁻¹ • W z
  have hp (z) : 0 < c z := by unfold c; positivity
  have hc : Measurable (fun z => (c z:ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.add (RandomPrincipal.measurable_norm _ hw))
  have hu (z) : ‖U z‖ ≤ 1 := by
    refine (norm_smul_le (c z:ℂ)⁻¹ (W z)).trans ?_
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (hp z).le,
      inv_mul_le_iff₀ (hp z),mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have hm (u : UnitTorusL2) : Measurable (fun z => U z u) := by
    letI := separableSpace_unitTorusL2
    exact hc.inv.smul (hw u)
  have he := measurable_mul_bareGreen_of_apply U zero_le_one hu hm 1 zero_lt_one
  obtain ⟨B,hB⟩ := free_factor a
  have eq : (fun z => W z * a.G) = fun z =>
      (c z:ℂ) • ((U z * bareGreen 1 zero_lt_one) * B) := by
    funext z
    rw [hB,← mul_assoc,← smul_mul_assoc,← smul_mul_assoc,
      show U z = (c z:ℂ)⁻¹ • W z from rfl,
      smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (hp z).ne')]
  rw [eq]
  have hs : Measurable (fun x : ℂ × Operator => x.1 • x.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun _ => continuous_id.smul continuous_const)
      (fun _ => (continuous_const.smul continuous_id).measurable)
  exact hs.comp (hc.prodMk ((continuous_mul_right B).measurable.comp he))

variable (d : Sample Z)

private def amount (z : Z) := 2+‖d.V z‖

private theorem ms : Measurable d.amount :=
  measurable_const.add (RandomPrincipal.measurable_norm d.V d.meas)

private def W (z : Z) : Operator := d.V z + (d.amount z:ℂ) • (1:Operator)

private theorem measurable_W (u : UnitTorusL2) : Measurable (fun z => d.W z u) := by
  letI := separableSpace_unitTorusL2
  have hh : Continuous (fun t : ℝ => (t:ℂ) • u) :=
    Complex.continuous_ofReal.smul continuous_const
  exact (d.meas u).add (hh.measurable.comp d.ms)

private def T (z : Z) : Hamiltonian :=
  d.A z + ((d.amount z:ℂ) • (1:Operator)).toLinearMap.comp UnitTorusDomain.subtype

private theorem shifted_apply (z : Z) (u : UnitTorusDomain) :
    d.T z u = d.A z u + (d.amount z:ℂ) • (u:UnitTorusL2) := rfl

private theorem reference_apply (z : Z) (u : UnitTorusDomain) :
    d.T z u = d.ref.D u + d.W z (u:UnitTorusL2) := by
  rw [shifted_apply,d.apply,add_assoc]
  rfl

private theorem gap (z : Z) (u : UnitTorusDomain) :
    ‖(u:UnitTorusL2)‖^2 ≤ 2*(⟪d.T z u,(u:UnitTorusL2)⟫_ℂ).re := by
  have hv : -(‖d.V z‖*‖(u:UnitTorusL2)‖^2) ≤ (⟪d.V z u,(u:UnitTorusL2)⟫_ℂ).re := by
    refine (abs_le.mp ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm (𝕜 := ℂ) (d.V z u) (u:UnitTorusL2)).trans ?_))).1
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((d.V z).le_opNorm _) (norm_nonneg _)
  rw [shifted_apply,d.apply,inner_add_left,inner_add_left,inner_smul_left,Complex.conj_ofReal,
    Complex.add_re,Complex.add_re,Complex.re_ofReal_mul,
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u:UnitTorusL2)).trans (Complex.ofReal_pow _ _).symm,
    Complex.ofReal_re,show algebraMap ℝ ℝ ‖(u:UnitTorusL2)‖ = ‖(u:UnitTorusL2)‖ by rfl,amount]
  linarith only [hv,d.ref.lower u,sq_nonneg ‖(u:UnitTorusL2)‖]

private theorem solve (z : Z) : ∃ R : Operator, IsDomainInverse (d.T z) R := by
  have h₀ : Coercive d.ref.D 2 0 := by
    intro u
    simpa only [zero_mul,add_zero] using d.ref.lower u
  have h₁ : Coercive (d.T z) 2 0 := by
    intro u
    simpa only [zero_mul,add_zero] using d.gap z u
  obtain ⟨R,hR,_⟩ := h₀.solve h₁ d.ref.inv (d.reference_apply z)
  exact ⟨R,hR⟩

private def R (z : Z) := (d.solve z).choose

private theorem spec (z : Z) : IsDomainInverse (d.T z) (d.R z) := (d.solve z).choose_spec


private def factor (z : Z) := 1+d.W z*d.ref.G

private theorem factorization (z : Z) :
    d.R z = d.ref.G * Ring.inverse (d.factor z) := by
  let G := d.ref.G
  let B := d.factor z
  let V := d.R z
  have hg := d.ref.inv
  have hi := d.spec z
  have hf (u : UnitTorusL2) : B u = d.T z ⟨G u,hg.inDomain u⟩ := by
    rw [d.reference_apply]
    change B u = d.ref.D ⟨d.ref.G u,hg.inDomain u⟩ + d.W z (G u)
    rw [hg.apply_inverse]
    rfl
  have he (u : UnitTorusL2) : V (B u) = G u := by
    rw [hf]
    exact hi.inverse_apply _
  have hu : IsUnit B := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    constructor
    · intro u v huv
      have hh : (⟨G u,hg.inDomain u⟩ : UnitTorusDomain) = ⟨G v,hg.inDomain v⟩ :=
        Subtype.ext ((he u).symm.trans ((congrArg V huv).trans (he v)))
      exact (hg.apply_inverse u).symm.trans
        ((congrArg d.ref.D hh).trans (hg.apply_inverse v))
    · intro u
      let g : UnitTorusDomain := ⟨V u,hi.inDomain u⟩
      refine ⟨d.ref.D g,?_⟩
      rw [hf]
      exact (congrArg (d.T z) (Subtype.ext (hg.inverse_apply g))).trans (hi.apply_inverse u)
  have hh : V * B = G := ContinuousLinearMap.ext he
  change V = G * Ring.inverse B
  rw [← hh,mul_assoc,Ring.mul_inverse_cancel B hu,mul_one]

private theorem mr : Measurable d.R := by
  have hf : Measurable d.factor :=
    (continuous_const.add continuous_id).measurable.comp
      (measurable_product d.ref d.W d.measurable_W)
  rw [show d.R = fun z => d.ref.G * Ring.inverse (d.factor z) from funext d.factorization]
  exact (continuous_const.mul continuous_id).measurable.comp
    (measurable_unitTorusOperator_inverse.comp hf)

private theorem source (z : Z) : Source (d.R z) := by
  have hi := d.spec z
  refine ⟨⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_,?_⟩,?_,?_⟩
  · have hs (x y : UnitTorusDomain) :
        ⟪d.T z x,(y:UnitTorusL2)⟫_ℂ = ⟪(x:UnitTorusL2),d.T z y⟫_ℂ := by
      rw [shifted_apply,shifted_apply,inner_add_left,inner_add_right,
        inner_smul_left,inner_smul_right,Complex.conj_ofReal,d.symmetric z]
    intro f g
    have he := hs ⟨d.R z f,hi.inDomain f⟩ ⟨d.R z g,hi.inDomain g⟩
    rw [hi.apply_inverse,hi.apply_inverse] at he
    exact he.symm
  · intro f
    have hb := d.gap z ⟨d.R z f,hi.inDomain f⟩
    rw [hi.apply_inverse] at hb
    change 0 ≤ (⟪d.R z f,f⟫_ℂ).re
    rw [← inner_conj_symm,Complex.conj_re]
    change ‖d.R z f‖^2 ≤ 2*(⟪f,d.R z f⟫_ℂ).re at hb
    linarith only [hb,sq_nonneg ‖d.R z f‖]
  · rw [d.factorization]
    exact d.ref.compact.comp_clm (Ring.inverse (d.factor z))
  · intro f g h
    have he : (⟨d.R z f,hi.inDomain f⟩ : UnitTorusDomain) =
        ⟨d.R z g,hi.inDomain g⟩ := Subtype.ext h
    rw [← hi.apply_inverse f,← hi.apply_inverse g,he]

/-- Every residual sample has a measurable positive compact inverse
after adding the scalar 2 + ‖V‖ to its full physical generator. -/
def resolver : Resolver d.A where
  shift := d.amount
  ms := d.ms
  R := d.R
  mr := d.mr
  source := d.source
  eqn := d.spec

@[simp] theorem resolver_shift (z : Z) : d.resolver.shift z = 2+‖d.V z‖ := rfl

end Critical.Modes.Sample
