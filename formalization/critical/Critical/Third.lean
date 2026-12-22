import Critical.MomentTest
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
# Sign of the third cumulant, §13

Use centered linear and quadratic terms X and Q. The centered expansion
error is bounded by η g² times the same L³ envelope. The contraction
estimates for X³ and X²Q are used separately, retaining the factors six
and two and both sides of the time split at one.
-/

noncomputable section
namespace Critical.Third
open Real MeasureTheory Set

/-- Four-dimensional heat density as a function of squared distance. -/
def heat (t s : ℝ) : ℝ := ((4*π*t)^2)⁻¹ * exp (-s/(4*t))

def cubeFactor : ℝ := ((4*π)^4*9)⁻¹

theorem cube_heat (s : ℝ) : heat 1 s ^ 3 = cubeFactor * heat (1/3) s := by
  unfold heat cubeFactor
  rw [mul_pow, ← Real.exp_nat_mul, show (↑(3:ℕ):ℝ)*(-s/(4*1)) = -s/(4*(1/3)) by norm_num; ring]
  field_simp
  ring

/-- Time has been shifted by 2/3 using the heat semigroup. -/
def short : ℝ :=
  cubeFactor^2 * ((4*π)^2)⁻¹ * ∫ t in (2/3:ℝ)..(5/3:ℝ), t ^ (-(2:ℝ))
def long : ℝ :=
  cubeFactor^2 * ((4*π)^2)⁻¹ * ∫ t in Ioi (5/3:ℝ), t ^ (-(2:ℝ))
def coefficient : ℝ := 1/(9*(4*π)^10)

theorem coefficient_pos : 0 < coefficient := by unfold coefficient; positivity

theorem combine_heat : 6*short + 3*(2*long) = coefficient := by
  have hs : (∫ t in (2/3:ℝ)..(5/3:ℝ), t ^ (-(2:ℝ))) = 9/10 := by
    rw [integral_rpow (Or.inr ⟨by norm_num, not_mem_uIcc_of_lt (by norm_num) (by norm_num)⟩),
      show (-(2:ℝ))+1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    norm_num
  have hl : (∫ t in Ioi (5/3:ℝ), t ^ (-(2:ℝ))) = 3/5 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) (by norm_num),
      show (-(2:ℝ))+1 = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  rw [short, long, hs, hl, cubeFactor, coefficient]
  field_simp
  ring

/-- Pointwise cubic error. The mixed correction is exactly 3 X²Q. -/
theorem pointwise {x q y g η t : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) (hη : η ≤ 1)
    (ht : 0 ≤ t) (hx : |x| ≤ g*t) (hq : |q| ≤ g^2*t) (hy : |y-x-q| ≤ η*g^2*t) :
    |y^3-x^3-3*(x^2*q)| ≤ (3*η+20*g)*g^4*t^3 := by
  have he : |y-x| ≤ 2*g^2*t := by
    have hu := abs_add_le (y-x-q) q
    rw [sub_add_cancel] at hu
    linarith only [hu, hq, hy, mul_le_mul_of_nonneg_right hη (by positivity : 0 ≤ g^2*t)]
  have heq : y^3-x^3-3*(x^2*q) =
      3*x^2*(y-x-q) + 3*x*(y-x)^2 + (y-x)^3 := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx 2)
    (by norm_num : (0:ℝ) ≤ 3)) hy (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 3))
    (pow_le_pow_left₀ (abs_nonneg _) he 2) (sq_nonneg _) (by positivity)
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) he 3
  linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_right hg' (by positivity : 0 ≤ g^5*t^3)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Q Y T : Ω → ℝ} {g η : ℝ}

theorem expansion (hg : 0 ≤ g) (hg' : g ≤ 1) (hη : η ≤ 1)
    (hiX : Integrable (fun ω => X ω^3) μ) (hiQ : Integrable (fun ω => X ω^2*Q ω) μ)
    (hiY : Integrable (fun ω => Y ω^3) μ) (hiT : Integrable (fun ω => T ω^3) μ)
    (he : ∀ᵐ ω ∂μ, 0 ≤ T ω ∧ |X ω| ≤ g*T ω ∧ |Q ω| ≤ g^2*T ω ∧
      |Y ω-X ω-Q ω| ≤ η*g^2*T ω) :
    |(∫ ω, Y ω^3 ∂μ) - (∫ ω, X ω^3 ∂μ) - 3*(∫ ω, X ω^2 * Q ω ∂μ)| ≤
      (3*η+20*g)*g^4*(∫ ω, T ω^3 ∂μ) := by
  have hn := (hiY.sub hiX).sub (hiQ.const_mul 3)
  rw [← integral_sub' hiY hiX, ← integral_const_mul, ← integral_sub' (hiY.sub hiX) (hiQ.const_mul 3),
    ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hn.norm (hiT.const_mul _) ?_)
  filter_upwards [he] with ω h
  rw [Real.norm_eq_abs]
  exact pointwise hg hg' hη h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Explicit condition to absorb all cubic remainders. In applications
r = N⁻¹, g² ≤ Kr, b ≥ b₀r, and the two normalized errors tend to zero. -/
theorem lower_bound {x q y b b₀ r K M δ c : ℝ}
    (hr : 0 ≤ r) (hb₀ : 0 < b₀) (hb : b₀*r ≤ b)
    (hg : 0 ≤ g) (hg₂ : g^2 ≤ K*r) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hexp : |y-x-3*q| ≤ (3*η+20*g)*g^4*M)
    (hX : |x - 6*b^2*short| ≤ δ*r^2) (hQ : |q - 2*b^2*long| ≤ δ*r^2)
    (hsmall : (3*η+20*g)*K^2*M + 4*δ ≤ coefficient*b₀^2-c) :
    c*r^2 ≤ y := by
  have he : |y-x-3*q| ≤ (3*η+20*g)*K^2*M*r^2 := by
    have hg₄ : g^4 ≤ (K*r)^2 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) hg₂ 2
    exact hexp.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg₄ (by positivity : 0 ≤ 3*η+20*g)) hM).trans_eq (by ring))
  have hl := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hb₀.le hr) hb 2) coefficient_pos.le
  linarith only [hl, congrArg (fun z : ℝ => b^2*z) combine_heat,
    (abs_le.mp he).1, (abs_le.mp hX).1, (abs_le.mp hQ).1,
    mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)]

open Filter Topology

theorem eventual_small {ι : Type*} {l : Filter ι} {K b₀ : ℝ} (hb₀ : 0 < b₀)
    {G H D M : ι → ℝ} (hG : Tendsto (fun j => G j*M j) l (𝓝 0))
    (hH : Tendsto (fun j => H j*M j) l (𝓝 0)) (hD : Tendsto D l (𝓝 0)) :
    ∀ᶠ j in l, (3*H j+20*G j)*K^2*M j + 4*D j ≤
      coefficient*b₀^2 - coefficient*b₀^2/2 := by
  have hh := (((hH.const_mul 3).add (hG.const_mul 20)).mul_const (K^2)).add (hD.const_mul 4)
  simp only [mul_zero, add_zero, zero_mul] at hh
  have hp : 0 < coefficient*b₀^2 - coefficient*b₀^2/2 := by
    linarith [mul_pos coefficient_pos (sq_pos_of_pos hb₀)]
  filter_upwards [hh.eventually (ge_mem_nhds hp)] with j hj
  linarith only [hj]

/-- Only this combination is needed for the sign. In particular a
lower bound from the short time interval can be used without proving
a large-torus limit for the nonnegative covariance pairing. -/
def Signal (x q b δ r : ℝ) : Prop :=
  coefficient*b^2 - 4*δ*r^2 ≤ x + 3*q

theorem Signal.of_contractions {x q b δ r : ℝ}
    (hX : |x - 6*b^2*short| ≤ δ*r^2) (hQ : |q - 2*b^2*long| ≤ δ*r^2) :
    Signal x q b δ r := by
  unfold Signal
  linarith only [congrArg (fun z : ℝ => b^2*z) combine_heat,
    (abs_le.mp hX).1,(abs_le.mp hQ).1]

theorem Signal.lower {x q y b b₀ r K M δ c : ℝ}
    (h : Signal x q b δ r) (hr : 0 ≤ r) (hb₀ : 0 < b₀) (hb : b₀*r ≤ b)
    (hg : 0 ≤ g) (hg₂ : g^2 ≤ K*r) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hexp : |y-x-3*q| ≤ (3*η+20*g)*g^4*M)
    (hsmall : (3*η+20*g)*K^2*M + 4*δ ≤ coefficient*b₀^2-c) :
    c*r^2 ≤ y := by
  have hg₄ : g^4 ≤ (K*r)^2 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) hg₂ 2
  have he := (abs_le.mp (hexp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg₄ (by positivity : 0 ≤ 3*η+20*g)) hM))).1
  have hl := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hb₀.le hr) hb 2) coefficient_pos.le
  unfold Signal at h
  linarith only [hl,h,he,mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)]

/-- At one observation point, the modified scalar is Y on the given
sample space. X and Q need not be functions of Y. -/
structure Contractions (μ : Measure Ω) (Y : Ω → ℝ) (r c : ℝ) where
  X : Ω → ℝ
  Q : Ω → ℝ
  T : Ω → ℝ
  g : ℝ
  η : ℝ
  K : ℝ
  δ : ℝ
  b : ℝ
  b₀ : ℝ
  scale : 0 ≤ r
  mass : 0 < b₀
  leading : b₀*r ≤ b
  coupling : 0 ≤ g
  coupling_small : g ≤ 1
  rate : g^2 ≤ K*r
  error : 0 ≤ η
  error_small : η ≤ 1
  integrableX : Integrable (fun ω => X ω^3) μ
  integrableQ : Integrable (fun ω => X ω^2*Q ω) μ
  integrableY : Integrable (fun ω => Y ω^3) μ
  integrableT : Integrable (fun ω => T ω^3) μ
  expansion : ∀ᵐ ω ∂μ, 0 ≤ T ω ∧ |X ω| ≤ g*T ω ∧ |Q ω| ≤ g^2*T ω ∧
    |Y ω-X ω-Q ω| ≤ η*g^2*T ω
  signal : Signal (∫ ω, X ω^3 ∂μ) (∫ ω, X ω^2*Q ω ∂μ) b δ r
  budget : (3*η+20*g)*K^2*(∫ ω, T ω^3 ∂μ) + 4*δ ≤ coefficient*b₀^2-c

variable {r c : ℝ}
theorem Contractions.positive (h : Contractions μ Y r c) :
    c*r^2 ≤ ∫ ω, Y ω^3 ∂μ := by
  have hn : 0 ≤ ∫ ω, h.T ω^3 ∂μ :=
    integral_nonneg_of_ae (h.expansion.mono fun _ hw => pow_nonneg hw.1 _)
  exact h.signal.lower h.scale h.mass h.leading h.coupling h.rate h.error hn
    (Critical.Third.expansion h.coupling h.coupling_small h.error_small h.integrableX h.integrableQ
      h.integrableY h.integrableT h.expansion) h.budget

/-- Supply the third-moment field of the characteristic-function test
from the actual contraction estimates, without a positivity hypothesis. -/
def momentTest (ν ρ : ProbabilityMeasure ℝ) (shift : ℝ) (hY : Measurable Y)
    (hLaw : μ.map Y = (ρ : Measure ℝ)) (h : Contractions μ Y r c)
    (hf : Integrable (fun x : ℝ => |x|^5) (ρ : Measure ℝ))
    (hc : (∫ x, x ∂(ρ : Measure ℝ)) = 0)
    (hsmall : 400*r^4*(1+∫ x, |x|^5 ∂(ρ : Measure ℝ))^2 ≤ c)
    (hcmp : ∀ s ∈ ({r^3, 2*r^3} : Set ℝ),
      ‖charFun ((ν : Measure ℝ).map (fun x => x-shift)) s -
        charFun (ρ : Measure ℝ) s‖ ≤ c/12*r^11) :
    MomentTest ν r c := by
  refine ⟨ρ,shift,hf,hc,?_,hsmall,hcmp⟩
  rw [← hLaw, integral_map hY.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  exact h.positive

end Critical.Third
