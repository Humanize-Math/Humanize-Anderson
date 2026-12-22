import Critical.Predictable

/-!
# Triangular changes of law for the score in §5

Each density is normalized conditionally on the previous coordinates.
Future factors integrate out, so the one-step exponential transform is
the conditional MGF under the full, jointly tilted probability law.
-/
noncomputable section
namespace Critical.ScoreNoise
open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped NNReal ENNReal
set_option maxHeartbeats 600000

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {n : ℕ} {D : ℕ → Ω → ℝ≥0∞} {X : ℕ → Ω → ℝ}
  {U : ℕ → Ω → ℝ≥0}

def moment (s x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp (s*x))
def normal (s : ℝ) (u : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (exp ((u:ℝ)*s^2/2))

structure Step (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (j : ℕ)
    (D : Ω → ℝ≥0∞) (X : Ω → ℝ) (U : Ω → ℝ≥0) : Prop where
  density : Measurable[ℱ (j+1)] D
  score : Measurable[ℱ (j+1)] X
  prior : Measurable[ℱ j] (fun ω => (U ω : ℝ))
  transform : ∀ (s : ℝ) (F : Ω → ℝ≥0∞), Measurable[ℱ j] F →
    (∫⁻ ω, F ω * (D ω * moment s (X ω)) ∂μ) = ∫⁻ ω, F ω * normal s (U ω) ∂μ

def weight (D : ℕ → Ω → ℝ≥0∞) (k : ℕ) (ω : Ω) : ℝ≥0∞ := ∏ j ∈ range k, D j ω

def law (μ : Measure Ω) (D : ℕ → Ω → ℝ≥0∞) (n : ℕ) := μ.withDensity (weight D n)

def Steps (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (n : ℕ)
    (D : ℕ → Ω → ℝ≥0∞) (X : ℕ → Ω → ℝ) (U : ℕ → Ω → ℝ≥0) : Prop :=
  ∀ j < n, Step μ ℱ j (D j) (X j) (U j)

namespace Steps
variable (q : Steps μ ℱ n D X U)
include q

theorem measurable_weight {k : ℕ} (hk : k ≤ n) : Measurable[ℱ k] (weight D k) := by
  refine Finset.measurable_prod _ fun j hj => ?_
  have h := mem_range.mp hj
  exact (q j (h.trans_le hk)).density.mono (ℱ.mono h) le_rfl

theorem reduce {j k : ℕ} (hj : j ≤ k) (hk : k ≤ n)
    {F : Ω → ℝ≥0∞} (hf : Measurable[ℱ j] F) :
    (∫⁻ ω, weight D k ω * F ω ∂μ) = ∫⁻ ω, weight D j ω * F ω ∂μ := by
  induction k, hj using Nat.le_induction with
  | base => rfl
  | @succ k hj ih =>
    have h := (q k hk).transform 0 (fun ω => weight D k ω * F ω)
      ((q.measurable_weight (by omega)).mul (hf.mono (ℱ.mono hj) le_rfl))
    refine Eq.trans ?_ (ih (by omega))
    simpa only [moment,normal,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,
      Real.exp_zero, ENNReal.ofReal_one,mul_one,one_mul,weight,prod_range_succ,mul_assoc,
      mul_comm,mul_left_comm] using h

theorem probability [IsProbabilityMeasure μ] : IsProbabilityMeasure (law μ D n) := by
  constructor
  have h := q.reduce (Nat.zero_le n) le_rfl (F := fun _ => 1) measurable_const
  rw [law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  simpa only [mul_one,weight,range_zero,prod_empty,lintegral_const,measure_univ] using h

theorem final_transform {j : ℕ} (hj : j < n) (s : ℝ)
    {F : Ω → ℝ≥0∞} (hf : Measurable[ℱ j] F) :
    (∫⁻ ω, F ω * moment s (X j ω) ∂law μ D n) =
      ∫⁻ ω, F ω * normal s (U j ω) ∂law μ D n := by
  have hm := (q.measurable_weight le_rfl).mono (ℱ.le n) le_rfl
  have hl : Measurable[ℱ (j+1)] (fun ω => F ω * moment s (X j ω)) :=
    (hf.mono (ℱ.mono (Nat.le_succ j)) le_rfl).mul
      ((measurable_const.mul (q j hj).score).exp.ennreal_ofReal)
  have hr : Measurable[ℱ j] (fun ω => F ω * normal s (U j ω)) :=
    hf.mul ((((q j hj).prior.mul_const _).div_const _).exp.ennreal_ofReal)
  rw [law,lintegral_withDensity_eq_lintegral_mul μ hm (hl.mono (ℱ.le _) le_rfl),
    lintegral_withDensity_eq_lintegral_mul μ hm (hr.mono (ℱ.le _) le_rfl)]
  refine (q.reduce hj le_rfl hl).trans (Eq.trans ?_ (q.reduce hj.le le_rfl hr).symm)
  have h := (q j hj).transform s (fun ω => weight D j ω * F ω)
    ((q.measurable_weight hj.le).mul hf)
  simpa only [weight,prod_range_succ,mul_assoc,mul_comm,mul_left_comm] using h

theorem increments [IsProbabilityMeasure μ] {B : ℝ≥0}
    (hb : ∀ j < n, ∀ ω, U j ω ≤ B) :
    Predictable.Increments (law μ D n) n ℱ X U := by
  let ν := law μ D n
  letI : IsProbabilityMeasure ν := q.probability
  refine ⟨fun j hj => (q j hj).score,fun j hj => (q j hj).prior,?_⟩
  intro j hj s
  let f (ω : Ω) := exp (s * X j ω)
  let g (ω : Ω) := exp ((U j ω : ℝ)*s^2/2)
  have hf : Measurable f := (measurable_const.mul
    ((q j hj).score.mono (ℱ.le _) le_rfl)).exp
  have hg : Measurable[ℱ j] g := (((q j hj).prior.mul_const _).div_const _).exp
  have hi : Integrable g ν := by
    refine (integrable_const (exp ((B:ℝ)*s^2/2))).mono'
      (hg.mono (ℱ.le _) le_rfl).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hb j hj ω)) (sq_nonneg _))
      (by norm_num))
  have hv : ∀ A : Set Ω, MeasurableSet[ℱ j] A →
      (∫⁻ ω in A, ENNReal.ofReal (f ω) ∂ν) = ∫⁻ ω in A, ENNReal.ofReal (g ω) ∂ν := by
    intro A hA
    have h := q.final_transform hj s (F := A.indicator (fun _ => 1))
      (measurable_const.indicator hA)
    rw [← lintegral_indicator (ℱ.le j A hA),← lintegral_indicator (ℱ.le j A hA)]
    refine Eq.trans ?_ (h.trans ?_)
    · apply lintegral_congr
      intro ω
      by_cases hw : ω ∈ A <;> simp [hw,f,moment]
    · apply lintegral_congr
      intro ω
      by_cases hw : ω ∈ A <;> simp [hw,g,normal]
  have hfi : Integrable f ν := by
    refine ⟨hf.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)).mpr ?_⟩
    have h := hv Set.univ MeasurableSet.univ
    rw [setLIntegral_univ,setLIntegral_univ] at h
    rw [h]
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)).mp hi.2
  change ν[f | ℱ j] =ᵐ[ν] g
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le j) hfi
    (fun _ _ _ => hi.integrableOn) ?_ hg.stronglyMeasurable.aestronglyMeasurable).symm
  intro A hA _
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le)
    hi.integrableOn.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le)
    hfi.integrableOn.aestronglyMeasurable, hv A hA]

end Steps
end Critical.ScoreNoise

