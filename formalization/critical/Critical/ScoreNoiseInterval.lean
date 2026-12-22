import Critical.ScoreNoiseProcess

/-!
# Truncation on all displacement intervals

One nonnegative error function works on every interval. Its integral
under the reference measure is at most the prescribed exponential loss.
-/
noncomputable section
namespace Critical.ScoreNoise.Process
open PAM4D FixedMass MeasureTheory ProbabilityTheory Finset Real Predictable
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
  {P : Measure T} {ρ : Measure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) P}
  {v B : ℝ≥0} {n : ℕ} {R A L : ℝ} (p : Process ρ W v n R)

def Primitive : Prop :=
  ∀ᵐ x ∂ρ, ∀ a b, a ≤ b →
    p.density x b - p.density x a =
      ∫ t in Set.Ioc a b, p.density x t * Predictable.total p.Y (n+1) (x,t)

def error (A : ℝ) (x : Ω) (t : ℝ) :=
  p.density x t * discarded A (Predictable.total p.Y (n+1) (x,t))

theorem error_nonnegative (A : ℝ) (x : Ω) (t : ℝ) : 0 ≤ p.error A x t :=
  mul_nonneg (p.nonnegative x t) (discarded_nonneg _ _)

theorem pointwise (ha : 0 ≤ A) (x : Ω) (t : ℝ) :
    |p.density x t * Predictable.total p.Y (n+1) (x,t)| ≤
      A*p.density x t + p.error A x t :=
  score_bound ha (p.nonnegative x t) _

variable [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]

theorem transfer {g : Ω × ℝ → ℝ} (hg : Integrable g p.ν) :
    Integrable (fun z => p.density z.1 z.2 * g z) (ρ.prod volume) ∧
      (∫ z, p.density z.1 z.2 * g z ∂ρ.prod volume) = ∫ z, g z ∂p.ν := by
  have hm : Measurable (fun z : Ω × ℝ => ENNReal.ofReal (p.density z.1 z.2)) :=
    p.measurable.ennreal_ofReal
  rw [p.joint] at hg ⊢
  rw [integrable_withDensity_iff_integrable_smul' hm (.of_forall fun _ =>
    ENNReal.ofReal_lt_top)] at hg
  rw [integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (p.nonnegative _ _),smul_eq_mul] at hg ⊢
  exact ⟨hg,trivial⟩

theorem integrate_error (hb : (v:ℝ)⁻¹ + n*R^2 ≤ (B:ℝ)) (h : 2*(B:ℝ)+L+1 ≤ A) :
    Integrable (Function.uncurry (p.error A)) (ρ.prod volume) ∧
      (∫ x, ∫ t, p.error A x t ∂volume ∂ρ) ≤ exp (-L) := by
  obtain ⟨hi,hb'⟩ := p.truncate hb h
  obtain ⟨he,hg⟩ := p.transfer hi
  have he' : Integrable (Function.uncurry (p.error A)) (ρ.prod volume) := he
  exact ⟨he',(integral_prod _ he').symm.trans_le (hg.trans_le hb')⟩

theorem interval (hp : p.Primitive)
    (hb : (v:ℝ)⁻¹ + n*R^2 ≤ (B:ℝ)) (h : 2*(B:ℝ)+L+1 ≤ A) (ha : 0 ≤ A) :
    ∀ᵐ x ∂ρ, ∀ a b, a ≤ b →
      |p.density x b - p.density x a| ≤ A * (∫ t in Set.Ioc a b, p.density x t) +
        ∫ t in Set.Ioc a b, p.error A x t := by
  letI := p.probability
  have hi : Integrable (Function.uncurry p.density) (ρ.prod volume) := by
    simpa only [mul_one] using (p.transfer (integrable_const (1:ℝ))).1
  have he := (p.integrate_error hb h).1
  filter_upwards [hp,hi.prod_right_ae,he.prod_right_ae] with x hx hip hie
  intro a b hab
  rw [hx a b hab,← Real.norm_eq_abs]
  let I := Set.Ioc a b
  have hi₀ : IntegrableOn (p.density x) I := hip.integrableOn
  have he₀ : IntegrableOn (p.error A x) I := hie.integrableOn
  rw [← integral_const_mul,← integral_add (hi₀.const_mul A) he₀]
  apply norm_integral_le_of_norm_le ((hi₀.const_mul A).add he₀)
  exact .of_forall fun t => (Real.norm_eq_abs _).trans_le (p.pointwise ha x t)

theorem realave {M h : ℝ} {F : Ω → ℝ → ℝ} (hp : p.Primitive)
    (hb : (v:ℝ)⁻¹ + n*R^2 ≤ (B:ℝ)) (hA : 2*(B:ℝ)+L+1 ≤ A) (ha : 0 ≤ A)
    (hh : 0 < h) (hs : h*A ≤ 1) (hm : 0 ≤ M)
    (hf : Measurable (Function.uncurry F)) (hF : ∀ x t, F x t ∈ Set.Icc 0 M) :
    (∫ x, ∫ t, p.density x t * F x t ∂volume ∂ρ) ≤
      2/h * (∫ x, ∫ t, p.density x t * RealAverage.forward h (F x) t ∂volume ∂ρ) +
        h*M*exp (-L) := by
  letI := p.probability
  exact Predictable.realave (p.increments hb) (p.variance hb) p.measurable p.nonnegative
    p.joint hp hA ha hh hs hm hf hF

end Critical.ScoreNoise.Process
