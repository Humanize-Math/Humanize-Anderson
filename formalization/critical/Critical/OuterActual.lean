import Critical.OuterVariance
import Critical.OuterBudget
import Critical.OuterCombine

/-! Uniformity over the matrix cube. Constants are chosen before the
cutoff and before the particular representative of the test function. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)
  (G : KineticMatrix) (hG : matrixCube G (1/8))
local notation "a" => physical φ W i G hG
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1
local notation "I₀" => Setup.contraction (a) μ

open Setup

private theorem action (T : Ω → UnitTorusOperator)
    (ht : ∀ u, Measurable (fun x => T x u)) {U : Ω → UnitTorusL2}
    (h : Measurable U) : Measurable (fun w => T w (U w)) := by
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun v w => T w v) (fun w => (T w).continuous) ht
  exact hm.comp (h.prodMk measurable_id)

private theorem fixed_action (u : UnitTorusL2) :
    Continuous (fun v : FieldSample => torusMultiplication v u) := by
  have hc : Continuous (fun v : FieldSample => torusMultiplication v) :=
    torusMultiplicationCLM.continuous
  have hu : Continuous (fun _ : FieldSample => u) := continuous_const
  exact hc.clm_apply hu

private theorem measurable_field (V : Ω → FieldSample) (hv : Measurable V)
    (u : UnitTorusL2) : Measurable (fun w => torusMultiplication (V w) u) :=
  (fixed_action u).measurable.comp hv

theorem physical_action {U : Ω → UnitTorusL2} (h : Measurable U) :
    Measurable (fun w => (a).X w (U w)) :=
  action (a).X (measurable_field _ (φ.measurable_sample W i.ε)) h

def linearCost (m : ℝ) := 2*m+4*sumCost
def counterCost (m : ℝ) := m+2*sumCost
def squareCost (m n : ℝ) := 2*(n*linearCost m)+2*(counterCost m)^2
def sourceCost (m n : ℝ) := m+2+squareCost m n+4*linearCost m

theorem sourceCost_nonneg {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) : 0 ≤ sourceCost m n := by
  have := sumCost_nonneg
  unfold sourceCost squareCost linearCost
  positivity

theorem actual_estimates {m n C : ℝ} {f : UnitTorusL2} {b : Probe f}
    (hs : (a).Small) (hp : (a).ProbeCost b C) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hN : Second μ (noise φ W i) (m/i.ε^4))
    (hv : ∀ B, Second μ (fun w => ((a).v w : UnitTorusL2)) B →
      Second μ (fun w => (a).X w ((a).v w)) (n*B/i.ε^4))
    (hw : ∀ B, Second μ (fun w => ((a).w I₀ w : UnitTorusL2)) B →
      Second μ (fun w => (a).X w ((a).w I₀ w)) (n*B/i.ε^4)) :
    let A := both (sourceCost m n)
    (a).Estimates b μ (counterCost m) (budget A (n*A) C (counterCost m)) := by
  let H := sourceCost m n
  let A := both H
  have hH : 0 ≤ H := sourceCost_nonneg hm hn
  have hA : 0 ≤ A := both_nonneg hH
  have hl : 0 ≤ linearCost m := by
    have := sumCost_nonneg
    unfold linearCost
    positivity
  have hd : 0 ≤ squareCost m n := by unfold squareCost; positivity
  have hx := hs.positive
  have hx' := hs.one_le
  have h₀ : Energy P (a).input (a).i.ε m 2 :=
    ⟨hm,by norm_num,hN,noise_variance φ W i⟩
  have hc := (a).contraction_estimate (φ.sample_real W i.ε) h₀ hs.length
  have hmeas : Measurable (a).input := physical_action φ W i G hG measurable_const
  have h₁ : (a).SourceCost μ (a).input A := by
    refine costs hs hmeas h₀ hH ?_ ?_ <;>
      refine le_trans ?_ (le_mul_of_one_le_right hH hx') <;>
      unfold H sourceCost <;> linarith only [hm,hl,hd]
  have hvm : Measurable (fun w => ((a).v w : UnitTorusL2)) :=
    (K_meas («a» := a)).comp hmeas
  have hym : Measurable ((a).centered I₀) :=
    (physical_action φ W i G hG hvm).sub measurable_const
  have hraw : Second μ ((a).centered I₀) (squareCost m n*(a).x/i.ε^4) := by
    refine remove_mean (B := n * linearCost m) hym ?_ hs hc.2.2
    have hvs := enlarge (h₀.smoothed hs.length) (allowance_le hs hm)
    exact enlarge (hv (linearCost m*(a).x) hvs) (by rw [mul_assoc]; exact le_rfl)
  have hy : Energy P ((a).centered I₀) (a).i.ε (squareCost m n*(a).x)
      (4*linearCost m*(a).x) := by
    refine ⟨by positivity,by positivity,hraw,?_⟩
    have hh := centered_variance φ W i G hG (A := m) (B := 2) h₀ hs.length
    refine ⟨hh.integrable,fun l => (hh.bound l).trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (allowance_le hs hm)
      (by norm_num : (0:ℝ) ≤ 2*2)).trans_eq (by unfold linearCost; ring)
  have h₂ : (a).SourceCost μ ((a).centered I₀) A := by
    refine costs hs hym hy hH (mul_le_mul_of_nonneg_right ?_ hx.le)
      (mul_le_mul_of_nonneg_right ?_ hx.le) <;>
      unfold H sourceCost <;> linarith only [hm,hl,hd]
  have hwm : Measurable (fun w => ((a).w I₀ w : UnitTorusL2)) :=
    (K_meas («a» := a)).comp hym
  exact estimates_of_sources hs hp hA (mul_nonneg hn hA) h₁ h₂ hc.1 hc.2.2
    (physical_action φ W i G hG hwm)
    (enlarge (hw (A*(a).x^2) h₂.smooth) (by rw [mul_assoc]; exact le_rfl))

end Critical.Trajectory.FirstContact.Outer
