import Critical.JointOffSnapshots
import FixedMass.PhysicalNonlinearLocalProduct
import FixedMass.NonlinearTripleIntegral

/-! Triple kernel integrals for the nonlinear derivative. The connector
includes the factor twice the squared radius. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 860000

abbrev space := UnitTorus × UnitTorus
abbrev haar : Measure space := (volume : Measure UnitTorus).prod volume

def integrand (K M : Test) (xy uv : space) :=
  K (xy.1,uv.1)*M uv*K (uv.2,xy.2)

theorem integrand_cont (K M : Test) : Continuous (Function.uncurry (integrand K M)) := by
  unfold Function.uncurry integrand
  fun_prop

theorem integrand_int (K M : Test) (xy : space) : Integrable (integrand K M xy) haar :=
  ((integrand_cont K M).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def triple (M K : Test) : Test where
  toFun := fun xy => ∫ uv, integrand K M xy uv ∂haar
  continuous_toFun := by
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := haar) (integrand_cont K M) isCompact_univ

theorem triple_measurable {Z : Type} [MeasurableSpace Z] {F : Z → Test} (hf : Measurable (joint F))
    (M : Test) : Measurable (joint (triple M ∘ F)) :=
  measurable_integral_triple_kernel volume (joint F) M hf M.continuous.measurable

def edge (b w : ℝ) (x y : UnitTorus) := Real.exp (-b*(dist x y/w))

def edgeBound (b A : ℝ) :=
  ∀ {w : ℝ}, 0 < w → ∀ x : UnitTorus, (∫ y : UnitTorus, edge b w x y) ≤ A*w^4

theorem edges {b : ℝ} (hb : 0 < b) : ∃ A : ℝ, 0 ≤ A ∧ edgeBound b A := by
  obtain ⟨A,hA,h⟩ := exists_unitHaar_lintegral_exp_distance_le hb
  refine ⟨A,hA,?_⟩
  intro w hw x
  have hc : Continuous (edge b w x) := by unfold edge; fun_prop
  have hi : Integrable (edge b w x) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.exp_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A*w^4)).mp
  rw [he]
  exact h hw x

variable {b w A D S H : ℝ} {M K : Test} {x y : UnitTorus}

theorem integrate_edges (h : edgeBound b A) (hw : 0 < w) (hS : 0 ≤ S)
    {F : space → ℝ} (hi : Integrable F haar)
    (hf : ∀ u v, |F (u,v)| ≤ S*(edge b w x u*edge b w y v)) :
    |∫ uv, F uv ∂haar| ≤ S*(A*w^4)^2 := by
  have hc : Continuous (fun uv : space => S*(edge b w x uv.1*edge b w y uv.2)) := by
    unfold edge
    fun_prop
  have hh := integral_mono hi.abs
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fun uv => hf uv.1 uv.2)
  rw [integral_const_mul,integral_prod_mul (edge b w x) (edge b w y)] at hh
  refine (abs_integral_le_integral_abs.trans hh).trans ?_
  have h₀ (z : UnitTorus) : 0 ≤ ∫ u, edge b w z u := integral_nonneg fun _ => Real.exp_nonneg _
  rw [sq (A*w^4)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h hw x) (h hw y)
    (h₀ y) ((h₀ x).trans (h hw x))) hS

def Link (M : Test) (w D b : ℝ) : Prop :=
  ∀ u v, |M (u,v)| ≤ D*w⁻¹^2*edge b w u v

private theorem edge_chain (hb : 0 < b) (hw : 0 < w) (x u v y : UnitTorus) :
    edge b w x u*edge b w u v*edge b w v y ≤
      edge (b/2) w x y*(edge (b/2) w x u*edge (b/2) w y v) := by
  have ht := add_le_add (dist_triangle x u y) (dist_triangle u v y)
  have he : dist x y + dist x u + dist v y ≤ 2*(dist x u+dist u v+dist v y) := by
    linarith only [ht,dist_nonneg (x := u) (y := v)]
  have he' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hw.le) hb.le
  unfold edge
  rw [dist_comm y v]
  simp only [← Real.exp_add,Real.exp_le_exp]
  simp only [div_eq_mul_inv] at he' ⊢
  linarith only [he']

theorem triple_decay (hb : 0 < b) (hw : 0 < w) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (ha : edgeBound (b/2) A) (hm : Link M w D b)
    (hk : ∀ x y, |K (x,y)| ≤ H*w⁻¹^6*edge b w x y) (x y : UnitTorus) :
    |triple M K (x,y)| ≤ H^2*D*A^2*w⁻¹^6*edge (b/2) w x y := by
  let S := (H*w⁻¹^6)^2*(D*w⁻¹^2)*edge (b/2) w x y
  have hS : 0 ≤ S := by unfold S edge; positivity
  refine (integrate_edges (x := x) (y := y) ha hw hS (integrand_int K M (x,y)) ?_).trans_eq ?_
  · intro u v
    unfold integrand
    rw [abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul (hk x u) (hm u v) (abs_nonneg _)
      (by unfold edge; positivity)) (hk v y) (abs_nonneg _) (by unfold edge; positivity)).trans ?_
    have he := mul_le_mul_of_nonneg_left (edge_chain hb hw x u v y)
      (by positivity : 0 ≤ (H*w⁻¹^6)^2*(D*w⁻¹^2))
    unfold S
    exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))
  · unfold S
    field_simp
    ring

end Critical.Shield.Alarm.OffBall.Source
