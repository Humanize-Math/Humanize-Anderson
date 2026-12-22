import Critical.ScoreNoiseShift

/-!
# The fixed-mask Gaussian score

The anchor is observed first. At layer j the mean and direction may
depend on the anchor, on external data and on the earlier layers.
No independence between the truncated score and an insertion event
is used.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory ProbabilityTheory Finset Real
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
  {P : Measure T} {ρ : Measure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) P}
  {v : ℝ≥0} {n : ℕ} {R : ℝ}

structure Process (ρ : Measure Ω) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (v : ℝ≥0) (n : ℕ) (R : ℝ) where
  filtration : Filtration ℕ (inferInstance : MeasurableSpace (Ω × ℝ))
  Z : ℕ → Ω → T
  m : ℕ → Ω × ℝ → RealTorusL2
  h : ℕ → Ω × ℝ → RealTorusL2
  nondegenerate : v ≠ 0
  initial : Fresh (ρ.prod (gaussianReal 0 v)) filtration 0 Prod.snd (gaussianReal 0 v)
  fresh : ∀ j < n, Fresh (ρ.prod (gaussianReal 0 v)) filtration (j+1)
    (fun z => Z j z.1) P
  mean : ∀ j < n, Measurable[filtration (j+1)] (m j)
  direction : ∀ j < n, Measurable[filtration (j+1)] (h j)
  bound : ∀ j < n, ∀ z, ‖h j z‖ ≤ R

namespace Process
variable (p : Process ρ W v n R)

def D : ℕ → Ω × ℝ → ℝ≥0∞
  | 0 => fun _ => 1
  | j+1 => fun z => ENNReal.ofReal (shift W (p.m j z) (p.Z j z.1))

def Y : ℕ → Ω × ℝ → ℝ
  | 0 => fun z => -z.2/(v:ℝ)
  | j+1 => fun z => score W (p.m j z) (p.h j z) (p.Z j z.1)

def U : ℕ → Ω × ℝ → ℝ≥0
  | 0 => fun _ => v⁻¹
  | j+1 => fun z => square (p.h j z)

def ν := law (ρ.prod (gaussianReal 0 v)) p.D (n+1)

def density (x : Ω) (t : ℝ) : ℝ :=
  gaussianPDFReal 0 v t * ∏ j ∈ range n, shift W (p.m j (x,t)) (p.Z j x)

theorem total (z : Ω × ℝ) :
    Predictable.total p.Y (n+1) z = -z.2/(v:ℝ) +
      ∑ j ∈ range n, (pair W (p.h j z) (p.Z j z.1) - ⟪p.m j z,p.h j z⟫_ℝ) := by
  rw [Predictable.total,sum_range_succ',add_comm]
  rfl

theorem nonnegative (x : Ω) (t : ℝ) : 0 ≤ p.density x t :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Finset.prod_nonneg fun _ _ => (exp_pos _).le)

theorem variance_bound (z : Ω × ℝ) :
    Predictable.variance p.U (n+1) z ≤ (v:ℝ)⁻¹ + n*R^2 := by
  rw [Predictable.variance,sum_range_succ',add_comm,U,NNReal.coe_inv]
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_sum (g := fun _ => R^2) ?_).trans_eq ?_
  · intro j hj
    rw [U,square_val]
    exact pow_le_pow_left₀ (norm_nonneg _) (p.bound j (mem_range.mp hj) z) _
  · simp

variable [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]

theorem steps : Steps (ρ.prod (gaussianReal 0 v)) p.filtration (n+1) p.D p.Y p.U := by
  intro j hj
  cases j with
  | zero => exact anchor p.initial p.nondegenerate
  | succ j =>
    have h := Nat.lt_of_succ_lt_succ hj
    exact shifted W (p.fresh j h) (p.mean j h) (p.direction j h)

theorem probability : IsProbabilityMeasure p.ν := p.steps.probability

theorem joint : p.ν = (ρ.prod volume).withDensity
    (fun z => ENNReal.ofReal (p.density z.1 z.2)) := by
  have hm := (p.steps.measurable_weight le_rfl).mono (p.filtration.le _) le_rfl
  have hg : Measurable (fun z : Ω × ℝ => gaussianPDF 0 v z.2) :=
    (measurable_gaussianPDF 0 v).comp measurable_snd
  rw [ν,law,gaussianReal_of_var_ne_zero 0 p.nondegenerate,
    prod_withDensity_right (measurable_gaussianPDF 0 v),
    ← withDensity_mul _ hg hm]
  congr 1
  funext z
  rw [Pi.mul_apply,weight,prod_range_succ',D,mul_one,density,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (shift_pos _ _ _).le)]
  rfl

theorem measurable : Measurable (Function.uncurry p.density) := by
  have hm := (p.steps.measurable_weight le_rfl).mono (p.filtration.le _) le_rfl
  have h : Function.uncurry p.density = fun z =>
      gaussianPDFReal 0 v z.2 * (weight p.D (n+1) z).toReal := by
    funext z
    rw [Function.uncurry_apply_pair,density,weight,prod_range_succ',D,mul_one]
    congr 1
    simp only [D,← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (shift_pos _ _ _).le),
      ENNReal.toReal_ofReal (prod_nonneg fun _ _ => (shift_pos _ _ _).le)]
  rw [h]
  exact ((measurable_gaussianPDFReal 0 v).comp measurable_snd).mul hm.ennreal_toReal

variable {B : ℝ≥0}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
theorem variance (hb : (v:ℝ)⁻¹ + n*R^2 ≤ (B:ℝ)) :
    ∀ᵐ z ∂p.ν, Predictable.variance p.U (n+1) z ≤ (B:ℝ) :=
  .of_forall fun z => (p.variance_bound z).trans hb

theorem increments (hb : (v:ℝ)⁻¹ + n*R^2 ≤ (B:ℝ)) :
    Predictable.Increments p.ν (n+1) p.filtration p.Y p.U := by
  apply p.steps.increments (B := B)
  intro j hj z
  apply NNReal.coe_le_coe.mp
  exact (Finset.single_le_sum (f := fun i => (p.U i z:ℝ)) (fun _ _ => NNReal.coe_nonneg _)
    (mem_range.mpr hj)).trans ((p.variance_bound z).trans hb)

theorem tail (hb : (v:ℝ)⁻¹ + n*R^2 ≤ (B:ℝ)) {A : ℝ} (ha : 0 ≤ A) :
    p.ν.real {z | A ≤ |Predictable.total p.Y (n+1) z|} ≤ 2*exp (-(A^2)/(2*(B:ℝ))) := by
  letI := p.probability
  exact (p.increments hb).tail (p.variance hb) ha

theorem truncate (hb : (v:ℝ)⁻¹ + n*R^2 ≤ (B:ℝ)) {A L : ℝ}
    (ha : 2*(B:ℝ)+L+1 ≤ A) :
    Integrable (fun z => Predictable.discarded A (Predictable.total p.Y (n+1) z)) p.ν ∧
      (∫ z, Predictable.discarded A (Predictable.total p.Y (n+1) z) ∂p.ν) ≤ exp (-L) := by
  letI := p.probability
  exact (p.increments hb).truncate (p.variance hb) ha

end Process
end Critical.ScoreNoise
