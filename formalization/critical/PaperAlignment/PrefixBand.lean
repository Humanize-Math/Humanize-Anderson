import Critical.JointCellWindow
import Critical.JointCellPrior

/-! A moment estimate at fixed heat time. Keep the low threshold separate
from the constants multiplying the random part of the estimate. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance prefixBandFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}



variable {V : Z → UnitTorusOperator} {hs : 0 < s} {N : ℝ} [IsProbabilityMeasure μ]

def budget (N A D : ℝ) (p : ℕ) :=
  A + D*(Real.sqrt p / Real.sqrt N + (1+p)/N)

theorem budget_pos (hn : 0 < N) (ha : 0 ≤ A) (hd : 0 < D) (p : ℕ) :
    0 < budget N A D p := by unfold budget; positivity

theorem budget_double (hn : 0 < N) (ha : 0 ≤ A) (hd : 0 ≤ D) (p : ℕ) :
    budget N A D (2*p) ≤ 2*budget N A D p := by
  have hh : Real.sqrt ((2*p:ℕ):ℝ) ≤ 2*Real.sqrt p := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) p]
  unfold budget
  rw [mul_add 2 A,mul_left_comm 2 D, mul_add 2 (_ / _),← mul_div_assoc,← mul_div_assoc 2]
  exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right hh (by positivity)) (div_le_div_of_nonneg_right
      (by push_cast; linarith) hn.le)) hd)

def Band (μ : Measure Z) {s : ℝ} (hs : 0 < s) (w : ℝ)
    (V : Z → UnitTorusOperator) (N A D : ℝ) : Prop :=
  ∀ p : ℕ, 0 < p → Entries μ p hs w V (budget N A D p)

omit [IsProbabilityMeasure μ] in
theorem Band.mono (h : Band μ hs w V N A D) (hw : 0 < w)
    (hn : 0 < N) (ha : 0 ≤ A) (hd : 0 < D) (ha' : A ≤ B) (hd' : D ≤ C) :
    Band μ hs w V N B C := by
  intro p hp
  exact (h p hp).mono hw (budget_pos hn ha hd p).le
    (add_le_add ha' (mul_le_mul_of_nonneg_right hd' (by positivity)))

omit [IsProbabilityMeasure μ] in
theorem Band.scale (h : Band μ hs w V N A D) (hw : 0 < w)
    (hn : 0 < N) (ha : 0 ≤ A) (hd : 0 < D) (hle : w ≤ t) (hup : t ≤ 2*w) :
    Band μ hs t V N (64*A) (64*D) := by
  intro p hp x y
  have hv := hw.trans_le hle
  have h0 := weight_pos hw x y
  have h1 := weight_pos hv x y
  have he := budget_pos hn ha hd p
  have h2 : t^6 ≤ 64*w^6 := (pow_le_pow_left₀ hv.le hup 6).trans_eq (by ring)
  refine (h p hp x y).mono (by positivity) (mul_le_mul (weight_mono hw hle x y)
    ?_ (by positivity) h1.le)
  rw [show budget N (64*A) (64*D) p = 64*budget N A D p by unfold budget; ring]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left h2 he.le).trans_eq (by ring))

omit [IsProbabilityMeasure μ] in
theorem entries_quadratic (hw : 0 < w)
    (hm : ∀ f, Measurable fun z => V z f)
    (hr : ∀ z f, unitTorusL2Conjugation (V z f) = V z (unitTorusL2Conjugation f))
    (h : Source.Moments μ id (Source.raw hs ∘ V) w N A 0)
    (hp : 0 < p) :
    Entries μ p hs w V (A*((1+p)/N)) := by
  intro x y
  have h₀ := weight_pos hw x y
  have hh : Moment μ p (envelopeAt (Source.raw hs ∘ V) id w x y) (A*((1+p)/N)) := by
    rw [show A*((1+(p:ℝ))/N) = scalar A N 0 p by unfold scalar; ring]
    exact h x y p hp
  have ht := hh.dom
    (by positivity : 0 ≤ weight w x y/w^6) (meas_kernel hm hs x y).norm (fun z => by
      let F := physicalHeatSmoothedKernel hs (V z) (x,y)
      have he : ‖F‖ = |F.re| := by
        conv_lhs => rw [← (show (F.re : ℂ) = F from
          physicalHeatSmoothedKernel_real_of_conjugation hs _ (hr z) x y)]
        rw [Complex.norm_real,Real.norm_eq_abs]
      change |‖F‖| ≤ weight w x y/w^6 * |w^6*(1+dist x y/w)^16*F.re|
      rw [abs_of_nonneg (norm_nonneg _),he,abs_mul,abs_of_nonneg (by positivity :
        0 ≤ w^6*(1+dist x y/w)^16),weight,physicalNonlinearWeight]
      let j := (1+dist x y/w)^16
      have hp : 0 < j := by unfold j; positivity
      change _ ≤ j⁻¹/w^6*(w^6*j*|F.re|)
      field_simp
      rw [le_div_iff₀ (by positivity)]
      exact le_of_eq (by ring))
  convert ht using 1
  ring

end Critical.Shield.Alarm.OffBall.Source.Arc
