import FixedMass.FourierConnector
import FixedMass.ScreeningMultiplication
import PAM4D.StochasticConnectorHierarchy

/-! The tested stochastic cumulant equation for the physical cutoff
flow at a positive scale. -/

open Finset Function MeasureTheory PAM4D
open scoped BigOperators Classical ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

variable {Ω Λ I : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype I]
  {p : Measure Ω} [IsProbabilityMeasure p]

def constantEnvelope {B : ℝ} (hB : 1 ≤ B) :
    ∀ ω : Ω, 1 ≤ (fun _ : Ω ↦ B) ω := fun _ ↦ hB

def boundedSample {B : ℝ} (hB : 1 ≤ B)
    (f : Ω → ℂ) (hf : Measurable f) (h : ∀ ω, ‖f ω‖ ≤ B) :
    momentEnvelopeAlgebra (fun _ : Ω ↦ B) (constantEnvelope hB) :=
  ⟨f, hf, 1, zero_le_one, 1, fun ω ↦ by simpa only [one_mul, pow_one] using h ω⟩

theorem uvOrderedCumulant_update_add_bounded {B : ℝ} (hB : 1 ≤ B)
    (X : I → Ω → ℂ) (i : I) (Y Z : Ω → ℂ)
    (hX : ∀ j, Measurable (X j)) (hY : Measurable Y) (hZ : Measurable Z)
    (hXb : ∀ j ω, ‖X j ω‖ ≤ B) (hYb : ∀ ω, ‖Y ω‖ ≤ B) (hZb : ∀ ω, ‖Z ω‖ ≤ B) :
    uvOrderedCumulant p (update X i (Y + Z)) =
      uvOrderedCumulant p (update X i Y) + uvOrderedCumulant p (update X i Z) := by
  classical
  let b := constantEnvelope (Ω := Ω) hB
  let hPow : ∀ n : ℕ, Integrable (fun _ : Ω ↦ B ^ n) p := fun n ↦ integrable_const (B ^ n)
  let E := momentEnvelopeExpectation (P := p) (hB := b) hPow
  let A (j : I) := boundedSample hB (X j) (hX j) (hXb j)
  let y := boundedSample hB Y hY hYb
  let z := boundedSample hB Z hZ hZb
  have hVal (v : momentEnvelopeAlgebra (fun _ : Ω ↦ B) b) :
      (fun j ↦ (update A i v j).1) = update X i v.1 := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj, A, boundedSample]
  have hEq (v : momentEnvelopeAlgebra (fun _ : Ω ↦ B) b) :
      finiteCumulantLinearSlot E A i v = uvOrderedCumulant p (update X i v.1) := by
    rw [finiteCumulantLinearSlot_apply, momentEnvelopeExpectation_cumulant hPow, hVal]
  have h := (finiteCumulantLinearSlot E A i).map_add y z
  rw [hEq, hEq, hEq] at h
  exact h

theorem cumulant_eq_integral_connector {B : ℝ} (hB : 1 ≤ B)
    (μ : Measure Λ) [IsFiniteMeasure μ]
    (X : I → Ω → ℂ) (i : I) (Y : Ω → ℂ) (left right : Λ → Ω → ℂ)
    (hX : ∀ j, Measurable (X j)) (hY : Measurable Y)
    (hXb : ∀ j ω, ‖X j ω‖ ≤ B) (hYb : ∀ ω, ‖Y ω‖ ≤ B)
    (hL : Measurable (uncurry left)) (hR : Measurable (uncurry right))
    (hLb : ∀ y ω, ‖left y ω‖ ≤ B) (hRb : ∀ y ω, ‖right y ω‖ ≤ B)
    (hEq : ∀ ω, Y ω = ∫ y, left y ω * right y ω ∂μ) :
    let b := constantEnvelope (Ω := Ω) hB
    let E := momentEnvelopeExpectation (P := p) (hB := b)
      (fun n ↦ integrable_const (B ^ n))
    let Z (j : I) := boundedSample hB (X j) (hX j) (hXb j)
    uvOrderedCumulant p (update X i Y) = ∫ y, cumulantConnectorSource E Z i
      (boundedSample hB (left y) (hL.comp (measurable_const.prodMk measurable_id)) (hLb y))
      (boundedSample hB (right y) (hR.comp (measurable_const.prodMk measurable_id)) (hRb y)) ∂μ := by
  classical
  intro b E Z
  let l (y : Λ) := boundedSample hB (left y) (hL.comp (measurable_const.prodMk measurable_id)) (hLb y)
  let r (y : Λ) := boundedSample hB (right y) (hR.comp (measurable_const.prodMk measurable_id)) (hRb y)
  let d := boundedSample hB Y hY hYb
  let hPow : ∀ n : ℕ, Integrable (fun _ : Ω ↦ B ^ n) p := fun n ↦ integrable_const (B ^ n)
  have hVal : (fun j ↦ (update Z i d j).1) = update X i Y := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [d, boundedSample]
    · simp [hj, Z, boundedSample]
  rw [← hVal, ← momentEnvelopeExpectation_cumulant hPow]
  have hInt (q : momentEnvelopeAlgebra (fun _ : Ω ↦ B) b) :
      Integrable (fun z : Λ × Ω ↦ q.1 z.2 * (l z.1 * r z.1).1 z.2) (μ.prod p) := by
    obtain ⟨hQ, c, hc, n, hq⟩ := q.property
    change Integrable (fun z : Λ × Ω ↦ q.1 z.2 * (left z.1 z.2 * right z.1 z.2)) (μ.prod p)
    have hMeas : Measurable (fun z : Λ × Ω ↦ q.1 z.2 * (left z.1 z.2 * right z.1 z.2)) :=
      (hQ.comp measurable_snd).mul (hL.mul hR)
    refine (integrable_const ((c * B ^ n) * (B * B))).mono' hMeas.aestronglyMeasurable ?_
    apply Filter.Eventually.of_forall
    intro z
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hq z.2)
      (mul_le_mul (hLb z.1 z.2) (hRb z.1 z.2) (norm_nonneg _) (zero_le_one.trans hB))
      (by positivity) (mul_nonneg hc (pow_nonneg (zero_le_one.trans hB) _))
  rw [momentEnvelopeCumulant_connector_integral μ b hPow Z i d (fun y ↦ l y * r y) hInt hEq]
  apply integral_congr_ae
  exact .of_forall fun y ↦ finiteCumulant_updated_mul E (momentEnvelopeExpectation_one hPow) Z i (l y) (r y)

theorem cumulant_updated_product_eq_source {B : ℝ} (hB : 1 ≤ B)
    (X : I → Ω → ℂ) (i : I) (left right : Ω → ℂ)
    (hX : ∀ j, Measurable (X j)) (hL : Measurable left) (hR : Measurable right)
    (hXb : ∀ j ω, ‖X j ω‖ ≤ B) (hLb : ∀ ω, ‖left ω‖ ≤ B) (hRb : ∀ ω, ‖right ω‖ ≤ B) :
    let b := constantEnvelope (Ω := Ω) hB
    let E := momentEnvelopeExpectation (P := p) (hB := b)
      (fun n ↦ integrable_const (B ^ n))
    let Z (j : I) := boundedSample hB (X j) (hX j) (hXb j)
    uvOrderedCumulant p (update X i (left * right)) =
      cumulantConnectorSource E Z i (boundedSample hB left hL hLb) (boundedSample hB right hR hRb) := by
  classical
  intro b E Z
  let l := boundedSample hB left hL hLb
  let r := boundedSample hB right hR hRb
  let hPow : ∀ n : ℕ, Integrable (fun _ : Ω ↦ B ^ n) p := fun n ↦ integrable_const (B ^ n)
  have hVal : (fun j ↦ (update Z i (l * r) j).1) = update X i (left * right) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [update_self]
      rfl
    · simp [hj, Z, boundedSample]
  rw [← hVal, ← momentEnvelopeExpectation_cumulant hPow]
  exact finiteCumulant_updated_mul E (momentEnvelopeExpectation_one hPow) Z i l r

theorem cumulant_eq_integral_product_cumulant {B : ℝ} (hB : 1 ≤ B)
    (μ : Measure Λ) [IsFiniteMeasure μ]
    (X : I → Ω → ℂ) (i : I) (Y : Ω → ℂ) (left right : Λ → Ω → ℂ)
    (hX : ∀ j, Measurable (X j)) (hY : Measurable Y)
    (hXb : ∀ j ω, ‖X j ω‖ ≤ B) (hYb : ∀ ω, ‖Y ω‖ ≤ B)
    (hL : Measurable (uncurry left)) (hR : Measurable (uncurry right))
    (hLb : ∀ y ω, ‖left y ω‖ ≤ B) (hRb : ∀ y ω, ‖right y ω‖ ≤ B)
    (hEq : ∀ ω, Y ω = ∫ y, left y ω * right y ω ∂μ) :
    uvOrderedCumulant p (update X i Y) =
      ∫ y, uvOrderedCumulant p (update X i (left y * right y)) ∂μ := by
  rw [cumulant_eq_integral_connector hB μ X i Y left right hX hY hXb hYb hL hR hLb hRb hEq]
  apply integral_congr_ae
  exact .of_forall fun y ↦ (cumulant_updated_product_eq_source hB X i (left y) (right y) hX
    (hL.comp (measurable_const.prodMk measurable_id)) (hR.comp (measurable_const.prodMk measurable_id))
    hXb (hLb y) (hRb y)).symm

theorem actual_cumulant_hasDerivAt_of_finite_connectors {J : Type*} [Fintype J]
    (μ : Measure Λ) [IsFiniteMeasure μ] {B s δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ)
    (X Y : I → ℝ → Ω → ℂ) (left right : I → J → Λ → Ω → ℂ)
    (hX : ∀ i t, Measurable (X i t)) (hY : ∀ i, Measurable (Y i s))
    (hBound : ∀ ω t, t ∈ Metric.ball s δ → ∀ i, ‖X i t ω‖ ≤ B ∧ ‖Y i t ω‖ ≤ B)
    (hDerivative : ∀ ω t, t ∈ Metric.ball s δ → ∀ i, HasDerivAt (fun u ↦ X i u ω) (Y i t ω) t)
    (hL : ∀ i j, Measurable (uncurry (left i j))) (hR : ∀ i j, Measurable (uncurry (right i j)))
    (hLb : ∀ i j y ω, ‖left i j y ω‖ ≤ B) (hRb : ∀ i j y ω, ‖right i j y ω‖ ≤ B)
    (hEq : ∀ i ω, Y i s ω = ∫ y, ∑ j, left i j y ω * right i j y ω ∂μ) :
    let b := constantEnvelope (Ω := Ω) hB
    let Z (i : I) := boundedSample hB (X i s) (hX i s)
      (fun ω ↦ (hBound ω s (Metric.mem_ball_self hδ) i).1)
    let E := momentEnvelopeExpectation (P := p) (hB := b)
      (fun n ↦ integrable_const (B ^ n))
    HasDerivAt (fun t ↦ uvOrderedCumulant p (fun i ↦ X i t))
      (∑ i, ∫ y, ∑ j, cumulantConnectorSource E Z i
        (boundedSample hB (left i j y) ((hL i j).comp (measurable_const.prodMk measurable_id))
          (hLb i j y))
        (boundedSample hB (right i j y) ((hR i j).comp (measurable_const.prodMk measurable_id))
          (hRb i j y)) ∂μ) s := by
  let l (i : I) (j : J) (y : Λ) := boundedSample hB (left i j y)
    ((hL i j).comp (measurable_const.prodMk measurable_id)) (hLb i j y)
  let r (i : I) (j : J) (y : Λ) := boundedSample hB (right i j y)
    ((hR i j).comp (measurable_const.prodMk measurable_id)) (hRb i j y)
  apply uvOrderedCumulant_hasDerivAt_connectorSum μ (constantEnvelope hB)
    (fun n ↦ integrable_const (B ^ n)) X Y hδ hX hY hBound hDerivative l r ?_ hEq
  intro i q
  obtain ⟨hQ, c, hc, n, hq⟩ := q.property
  change Integrable (fun z : Λ × Ω ↦ q.1 z.2 * ∑ j, (left i j z.1 z.2) * (right i j z.1 z.2))
    (μ.prod p)
  have hMeas : Measurable (fun z : Λ × Ω ↦
      q.1 z.2 * ∑ j, left i j z.1 z.2 * right i j z.1 z.2) :=
    (hQ.comp measurable_snd).mul (Finset.measurable_sum _ (fun j _ ↦ (hL i j).mul (hR i j)))
  refine (integrable_const ((c * B ^ n) * (Fintype.card J * (B * B)))).mono' hMeas.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro z
  rw [norm_mul]
  have hSum : ‖∑ j, left i j z.1 z.2 * right i j z.1 z.2‖ ≤ Fintype.card J * (B * B) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : J, B * B := Finset.sum_le_sum (fun j _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (hLb i j z.1 z.2) (hRb i j z.1 z.2) (norm_nonneg _)
          (zero_le_one.trans hB))
      _ = _ := by simp
  exact mul_le_mul (hq z.2) hSum (norm_nonneg _) (mul_nonneg hc (pow_nonneg (zero_le_one.trans hB) _))

end FixedMass
