import Critical.Bernoulli
import Critical.Insertion
import Critical.TraceOverlap
import Critical.SiteAverage

/-!
# Summing single-cell changes in the Bernoulli interpolation, §6

At each site the refreshed configuration is independent of that site's
activation event. The configurations have a common law. No independence
between sites is required. This lets the overlap estimate be used once,
with no factor counting the cells.
-/
noncomputable section
namespace Critical
open MeasureTheory ProbabilityTheory Finset

/-- Data for (costtr) at one level and one interpolation parameter.
The majorants w are evaluated on a common reference space T. Z represents
one plus the projected damped trace and c includes the deterministic
scale and damping factors. The additive errors are summed separately. -/
structure SiteEstimate {n : ℕ} (F : Cells.Mask n → ℝ)
    (Δ : Fin n → Cells.Mask n → ℝ) (t a e : ℝ) where
  Ω : Type
  T : Type
  [mΩ : MeasurableSpace Ω]
  [mT : MeasurableSpace T]
  μ : Measure Ω
  ν : Measure T
  source : IsProbabilityMeasure μ
  reference : IsProbabilityMeasure ν
  D : Fin n → Set Ω
  refresh : Fin n → Ω → T
  w : Fin n → T → ℝ
  Z : T → ℝ
  p : ℝ
  c : ℝ
  err : Fin n → ℝ
  positive : 0 ≤ p
  activation : ∀ i, MeasurableSet (D i)
  measurable : ∀ i, Measurable (refresh i)
  law : ∀ i, μ.map (refresh i) = ν
  independent : ∀ i,
    IndepFun ((D i).indicator (fun _ => (1 : ℝ))) (refresh i) μ
  probability : ∀ i, μ.real (D i) ≤ p
  weight_measurable : ∀ i, Measurable (w i)
  weight_integrable : ∀ i, Integrable (w i) ν
  weight_nonneg : ∀ i z, 0 ≤ w i z
  integrable : Integrable Z ν
  nonneg : ∀ z, 0 ≤ Z z
  geometry : ∀ z, TraceOverlap (fun i => w i z) (Z z) c
  expectation : (∫ z, Z z ∂ν) = Cells.mean F t
  single : ∀ i, Nonempty (SiteAverage (Cells.mean (Δ i) t)
    (∫ ω, (D i).indicator (fun _ => (1:ℝ)) ω * w i (refresh i ω) ∂μ) (err i))
  relative : c * p ≤ a
  additive : ∑ i, err i ≤ e

namespace SiteEstimate
variable {n : ℕ} {F : Cells.Mask n → ℝ} {Δ : Fin n → Cells.Mask n → ℝ}
    {t a e : ℝ} (b : SiteEstimate F Δ t a e)

/-- Retain the single-ball probability and the sum of remainders explicitly
before charging them against the level's two budgets. -/
theorem costtr : ∑ i, Cells.mean (Δ i) t ≤ b.c * b.p * Cells.mean F t + ∑ i, b.err i := by
  letI : MeasurableSpace b.Ω := b.mΩ
  letI : MeasurableSpace b.T := b.mT
  have h := Insertion.resampled_sum (μ := b.μ) (ν := b.ν)
    univ b.D b.refresh b.w (fun z => b.c * b.Z z) b.p b.positive
    (fun i _ => b.activation i) (fun i _ => b.measurable i) (fun i _ => b.law i)
    (fun i _ => b.independent i) (fun i _ => b.probability i)
    (fun i _ => b.weight_measurable i) (fun i _ => b.weight_integrable i)
    (fun i _ => b.weight_nonneg i) (b.integrable.const_mul b.c) (fun z => (b.geometry z).bound)
  rw [integral_const_mul, b.expectation, ← mul_assoc, mul_comm b.p] at h
  refine (sum_le_sum (fun i _ => (b.single i).some.bound)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add h le_rfl

include b
theorem bound : ∑ i, Cells.mean (Δ i) t ≤ a * Cells.mean F t + e := by
  have hm : 0 ≤ Cells.mean F t := by
    rw [← b.expectation]
    exact integral_nonneg b.nonneg
  exact b.costtr.trans (add_le_add (mul_le_mul_of_nonneg_right b.relative hm) b.additive)

theorem slope {G : Cells.Mask n → ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i x, |Cells.difference G i x| ≤ Δ i x) :
    |Cells.slope G t| ≤ a * Cells.mean F t + e := by
  refine (Cells.slope_bound _ ht).trans (le_trans ?_ b.bound)
  exact sum_le_sum fun i _ => sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h i x) (Cells.weight_nonneg x ht)
end SiteEstimate

abbrev CellBudget {n : ℕ} (F : Cells.Mask n → ℝ) (t a e : ℝ) :=
  SiteEstimate F (fun i x => |Cells.difference F i x|) t a e

end Critical
