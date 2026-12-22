import Critical.AnnulusGauss

/-! Orthogonal Gaussian coordinates give independent Banach-valued blocks. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]


variable [CompleteSpace H] {d : Gauss P H} {I : H →L[ℝ] B} {a : H}
  {T : Ω → B} {k : Lp ℝ 2 ξ →ₗᵢ[ℝ] H}


omit [CompleteSpace H] in
theorem Gauss.subtract (d : Gauss P H) (u v : H) :
    ∀ᵐ z ∂P, d.read (u-v) z = d.read u z - d.read v z := by
  filter_upwards [d.linear (u-v) v] with z hz
  rw [sub_add_cancel] at hz
  exact eq_sub_iff_add_eq.mpr hz.symm

def probe (I : H →L[ℝ] B) (ℓ : B →L[ℝ] ℝ) := (ℓ.comp I).adjoint 1

omit [MeasurableSpace B] in
theorem probe_eval (I : H →L[ℝ] B) (ℓ : B →L[ℝ] ℝ) (u : H) :
    ⟪u,probe I ℓ⟫_ℝ = ℓ (I u) := by
  simp only [probe,ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.comp_apply,
    RCLike.inner_apply,conj_trivial,mul_one,one_mul]

structure Gauss.Test (d : Gauss P H) (T : Ω → B) (I : H →L[ℝ] B) : Prop where
  measured : Measurable T
  linear : ∀ ℓ : B →L[ℝ] ℝ, ∀ᵐ z ∂P, d.read (probe I ℓ) z = ℓ (T z)

structure Projection (d : Gauss P H) (T : Ω → B) (I : H →L[ℝ] B) (a : H)
    (k : Lp ℝ 2 ξ →ₗᵢ[ℝ] H) (X : Ω → E) (J : Lp ℝ 2 ξ →L[ℝ] E) where
  test : d.Test T I
  localTest : d.Test X (J.comp k.toContinuousLinearMap.adjoint)
  norm : ‖a‖ = 1
  orthogonal : ∀ v, ⟪k v,a⟫_ℝ = 0
  F : E →L[ℝ] B
  directions : ∀ u, F (J u) = I (k u)

namespace Projection
variable (p : Projection d T I a k X J)

def exterior (z : Ω) := T z - p.F (X z) - d.read a z • I a

def complement (ℓ : B →L[ℝ] ℝ) :=
  probe I ℓ - k (probe J (ℓ.comp p.F)) - ℓ (I a) • a

omit [MeasurableSpace E] in
theorem local_probe (q : E →L[ℝ] ℝ) :
    probe (J.comp k.toContinuousLinearMap.adjoint) q = k (probe J q) := by
  apply ext_inner_left ℝ
  intro u
  change _ = ⟪u,k.toContinuousLinearMap (probe J q)⟫_ℝ
  rw [probe_eval,ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_left,
    probe_eval]

theorem outside (ℓ : B →L[ℝ] ℝ) (v : Lp ℝ 2 ξ) :
    ⟪p.complement ℓ,k v⟫_ℝ = 0 := by
  rw [real_inner_comm,complement,inner_sub_right,inner_sub_right,probe_eval,
    k.inner_map_map,probe_eval,real_inner_smul_right,p.orthogonal,
    ContinuousLinearMap.comp_apply,p.directions]
  ring

theorem perpendicular (ℓ : B →L[ℝ] ℝ) :
    ⟪p.complement ℓ,a⟫_ℝ = 0 := by
  rw [complement,inner_sub_left,inner_sub_left,p.orthogonal,real_inner_smul_left,
    real_inner_self_eq_norm_sq,p.norm,real_inner_comm,probe_eval]
  ring

include p in
theorem code (ℓ : E →L[ℝ] ℝ) :
    ∀ᵐ z ∂P, d.read (k (probe J ℓ)) z = ℓ (X z) := by
  rw [← local_probe]
  exact p.localTest.linear ℓ

theorem reads (ℓ : B →L[ℝ] ℝ) :
    ∀ᵐ z ∂P, d.read (p.complement ℓ) z = ℓ (p.exterior z) := by
  unfold complement
  filter_upwards [d.subtract (probe I ℓ - k (probe J (ℓ.comp p.F))) (ℓ (I a) • a),
    d.subtract (probe I ℓ) (k (probe J (ℓ.comp p.F))),p.test.linear ℓ,p.code (ℓ.comp p.F),
    d.scalar (ℓ (I a)) a] with z hz hu hℓ hm ht
  rw [hz,hu,hℓ,hm,ht,exterior,map_sub,map_sub,map_smul,ContinuousLinearMap.comp_apply,
    smul_eq_mul,mul_comm]

end Projection
end Critical.Tangent.Cylindrical

