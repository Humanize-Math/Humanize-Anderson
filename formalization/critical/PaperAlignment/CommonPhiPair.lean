import PaperAlignment.CommonPhiProfile
import Critical.MaskHeatMoment

/-! Composition of the kernel with a bounded mask and its adjoint
retains a second moment of at most 64σ. No reflection invariance
of the matrix is needed for either row or column. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {σ t n : ℝ}

open private reflected from Critical.MaskHeatMoment
private abbrev μ : Measure UnitTorus := volume

theorem pair_continuous (hG : matrixCube G (1/8)) (hσ : 0 < σ) :
    Continuous (fun z : UnitTorus × UnitTorus => pair G σ z.1 z.2) := by
  let F (z : UnitTorus × UnitTorus) (u : UnitTorus) :=
    profile G σ (z.1-u) * profile G σ (z.2-u)
  have hc := profile_continuous hG hσ
  have hf : Continuous (Function.uncurry F) := by
    exact (hc.comp ((continuous_fst.comp continuous_fst).sub continuous_snd)).mul
      (hc.comp ((continuous_snd.comp continuous_fst).sub continuous_snd))
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ:=μ) hf isCompact_univ

theorem two_step (hG : matrixCube G (1/8)) (hσ : 0 < σ)
    {K J : UnitTorus × UnitTorus → ℂ} (hk : Measurable K) (hj : Measurable J)
    {B : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B) (hJ : ∀ z, ‖J z‖ ≤ B)
    (hu : ∀ z, ‖K z‖ ≤ profile G σ (z.1-z.2))
    (hv : ∀ z, ‖J z‖ ≤ profile G σ (z.2-z.1)) :
    HasMoment (boundedIntegralKernelOperator hk hb hK *
      boundedIntegralKernelOperator hj hb hJ) (64*σ) := by
  let p : C(UnitTorus × UnitTorus, ℝ) :=
    ⟨fun z => pair G σ z.1 z.2,pair_continuous hG hσ⟩
  have hc := profile_continuous hG hσ
  have he (z : UnitTorus × UnitTorus) :
      ‖boundedKernelCompose μ K J z‖ ≤ pair G σ z.1 z.2 := by
    have hh : Continuous (fun x : UnitTorus => profile G σ (z.1-x) * profile G σ (z.2-x)) :=
      (hc.comp (continuous_const.sub continuous_id)).mul
        (hc.comp (continuous_const.sub continuous_id))
    have hi := hh.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun x => norm_nonneg _) hi (.of_forall fun x => ?_))
    change ‖K (z.1,x) * J (x,z.2)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hu _) (hv _) (norm_nonneg _) (norm_nonneg _)
  have hh (z) : ‖boundedKernelCompose μ K J z‖ ≤ ‖p‖ :=
    (he z).trans ((le_abs_self (p z)).trans (p.norm_coe_le_norm z))
  rw [boundedIntegralKernelOperator_mul hk hj hb hb (norm_nonneg p) hK hJ hh]
  refine ⟨⟨_,_,norm_nonneg p,boundedKernelCompose_measurable hk hj,hh,?_,?_⟩,rfl⟩
  · refine .of_forall fun x => ?_
    have hi : Continuous (fun y : UnitTorus => p (x,y) * dist x y^2) :=
      (p.continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_const.dist continuous_id).pow 2)
    exact (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
      (hi.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _))
      (.of_forall fun y => mul_le_mul_of_nonneg_right (he (x,y)) (sq_nonneg _))).trans
      (pair_moment hG hσ x)
  · refine .of_forall fun y => ?_
    have hi : Continuous (fun x : UnitTorus => p (y,x) * dist y x^2) :=
      (p.continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_const.dist continuous_id).pow 2)
    refine (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
      (hi.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _))
      (.of_forall fun x => ?_)).trans (pair_moment hG hσ y)
    change ‖boundedKernelCompose μ K J (x,y)‖ * dist x y ^ 2 ≤ pair G σ y x * dist y x ^ 2
    rw [pair_swap,dist_comm y x]
    exact mul_le_mul_of_nonneg_right (he (x,y)) (sq_nonneg _)

theorem masked_heat (hG : matrixCube G (1/8)) (hσ : 0 < σ)
    {K : UnitTorus × UnitTorus → ℂ} (hk : Measurable K)
    {B : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B)
    (hu : ∀ z, ‖K z‖ ≤ profile G σ (z.2-z.1)) (m : C(UnitTorus, ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) :
    HasMoment ((boundedIntegralKernelOperator hk hb hK).adjoint * Screen.multiplication m *
      boundedIntegralKernelOperator hk hb hK) (64*σ) := by
  let J := fun z : UnitTorus × UnitTorus => conj (K z.swap)
  have hj : Measurable J := Complex.continuous_conj.measurable.comp (hk.comp measurable_swap)
  have hJ (z) : ‖J z‖ ≤ B := by unfold J; rw [Complex.norm_conj]; exact hK _
  have hv (z) : ‖J z‖ ≤ profile G σ (z.1-z.2) := by
    unfold J
    rw [Complex.norm_conj]
    exact hu _
  let g : C(UnitTorus, ℂ) := ⟨fun x => (m x : ℂ),Complex.continuous_ofReal.comp m.continuous⟩
  have hg (z : UnitTorus × UnitTorus) : ‖J z * g z.2‖ ≤ ‖J z‖ := by
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    change ‖(m z.2 : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_of_nonneg (hm _).1]
    exact (hm _).2
  have hW (f : UnitTorusL2) :
      (⇑(Screen.multiplication m f)) =ᵐ[μ] fun x => g x * f x :=
    torusMultiplication_coe g f
  rw [reflected hk hb hK hj hJ (fun _ => rfl),
    boundedIntegralKernelOperator_mul_pointwise hj hb hb hJ g.continuous.measurable
      (Screen.multiplication m) hW (fun z => (hg z).trans (hJ z))]
  exact two_step hG hσ _ hk hb _ hK (fun z => (hg z).trans (hv z)) hu

#print axioms masked_heat
end Critical.Shield.Prescribed.Phi
