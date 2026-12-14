import FixedMass.ActivationDecisionDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Realization of the history weight in v9, §10.3, using fresh
independent uniform marks. -/

open MeasureTheory Set

noncomputable section
namespace FixedMass.ActivationDecisionTree

/-- One independent uniform mark is read at each successive decision. -/
def Marks : ℕ → Type
  | 0 => Unit
  | n + 1 => ℝ × Marks n

instance marksMeasurableSpace : (n : ℕ) → MeasurableSpace (Marks n)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | n + 1 =>
    letI := marksMeasurableSpace n
    inferInstanceAs (MeasurableSpace (ℝ × Marks n))

def uniformMark : Measure ℝ := volume.restrict (Icc 0 1)

instance uniformMarkProbability : IsProbabilityMeasure uniformMark where
  measure_univ := by rw [uniformMark, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

def marksMeasure : (n : ℕ) → Measure (Marks n)
  | 0 => Measure.dirac ()
  | n + 1 => uniformMark.prod (marksMeasure n)

instance marksMeasureProbability : (n : ℕ) → IsProbabilityMeasure (marksMeasure n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | n + 1 =>
    letI := marksMeasureProbability n
    inferInstanceAs (IsProbabilityMeasure (uniformMark.prod (marksMeasure n)))

def draw : {n : ℕ} → ActivationDecisionTree n → ℝ → Marks n → History n
  | _, .empty, _, _ => ()
  | _, .split d next, t, u =>
    let b := decide (u.1 ≤ d.probability t)
    (b, (next b).draw t u.2)

private theorem decide_le_fiber (p : ℝ) (b : Bool) :
    {u : ℝ | decide (u ≤ p) = b} = if b then Iic p else Ioi p := by
  cases b <;> ext u <;> simp [not_le]

private theorem measurableSet_decide_le_fiber (p : ℝ) (b : Bool) :
    MeasurableSet {u : ℝ | decide (u ≤ p) = b} := by
  rw [decide_le_fiber]
  cases b
  · exact measurableSet_Ioi
  · exact measurableSet_Iic

private theorem uniformMark_fiber (d : ActivationDecision) (t : ℝ) (b : Bool)
    (h₀ : 0 ≤ d.probability t) (h₁ : d.probability t ≤ 1) :
    uniformMark {u : ℝ | decide (u ≤ d.probability t) = b} =
      ENNReal.ofReal (d.factor t b) := by
  rw [uniformMark, decide_le_fiber, Measure.restrict_apply' measurableSet_Icc]
  cases b with
  | false =>
    have hset : Ioi (d.probability t) ∩ Icc 0 1 = Ioc (d.probability t) 1 := by
      ext u
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h₀.trans h.1.le, h.2⟩⟩
    simp [ActivationDecision.factor, hset, Real.volume_Ioc]
  | true =>
    have hset : Iic (d.probability t) ∩ Icc 0 1 = Icc 0 (d.probability t) := by
      ext u
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans h₁⟩⟩
    simp [ActivationDecision.factor, hset, Real.volume_Icc]

private theorem drawFiber_split {n : ℕ} (d : ActivationDecision)
    (next : Bool → ActivationDecisionTree n) (t : ℝ) (p : History (n + 1)) :
    {u : Marks (n + 1) | (split d next).draw t u = p} =
      {u : ℝ | decide (u ≤ d.probability t) = p.1} ×ˢ
        {u : Marks n | (next p.1).draw t u = p.2} := by
  rcases p with ⟨b, q⟩
  ext u
  change ((decide (u.1 ≤ d.probability t),
      (next (decide (u.1 ≤ d.probability t))).draw t u.2) = (b, q)) ↔
    (decide (u.1 ≤ d.probability t) = b ∧ (next b).draw t u.2 = q)
  constructor
  · intro h
    have h₁ : decide (u.1 ≤ d.probability t) = b := congrArg Prod.fst h
    have h₂ : (next (decide (u.1 ≤ d.probability t))).draw t u.2 = q := congrArg Prod.snd h
    exact ⟨h₁, by simpa only [h₁] using h₂⟩
  · rintro ⟨h₁, h₂⟩
    simp only [h₁, h₂]

theorem measurableSet_drawFiber {n : ℕ} (tree : ActivationDecisionTree n)
    (t : ℝ) (p : History n) :
    MeasurableSet {u : Marks n | tree.draw t u = p} := by
  induction tree with
  | empty =>
    change Unit at p
    cases p
    simp [draw]
  | split d next ih =>
    rw [drawFiber_split]
    exact (measurableSet_decide_le_fiber _ _).prod (ih p.1 p.2)

/-- Conditional on the fixed real input, the probability of a complete
decision history is the product of its successive conditional
Bernoulli factors. -/
theorem marksMeasure_drawFiber {n : ℕ} (tree : ActivationDecisionTree n)
    (err : ℕ → ℝ) (t : ℝ) (h : tree.ScoreBound err t) (p : History n) :
    marksMeasure n {u : Marks n | tree.draw t u = p} = ENNReal.ofReal (tree.weight t p) := by
  induction tree with
  | empty =>
    change Unit at p
    cases p
    simp [draw, marksMeasure, weight]
  | @split n d next ih =>
    rw [drawFiber_split]
    change (uniformMark.prod (marksMeasure n))
        ({u : ℝ | decide (u ≤ d.probability t) = p.1} ×ˢ
          {u : Marks n | (next p.1).draw t u = p.2}) = _
    rw [Measure.prod_prod, uniformMark_fiber d t p.1 h.1 h.2.1,
      ih p.1 (h.2.2.2.2 p.1) p.2]
    have hTail := (next p.1).weight_nonneg err t (h.2.2.2.2 p.1) p.2
    rw [← ENNReal.ofReal_mul' hTail]
    rfl

end FixedMass.ActivationDecisionTree
