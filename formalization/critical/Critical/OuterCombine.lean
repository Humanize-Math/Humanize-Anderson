import Critical.OuterCost

/-! Assembly of the two outer correctors. All vector and commutator
bounds hold for the same sample and the same counterterm. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Setup
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {a : Setup Ω} {U Y : Ω → UnitTorusL2} {A B C J D : ℝ} {μ : Measure Ω}
  {f : UnitTorusL2} {b : Probe f}

omit [MeasurableSpace Ω] in
private theorem interchange (w : Ω) (v : UnitTorusDomain) :
    a.X w (b.mul v) = torusMultiplication b.ψ (a.X w v) := by
  apply Lp.ext
  filter_upwards [torusMultiplication_coe (a.field w) (torusMultiplication b.ψ v),
    torusMultiplication_coe b.ψ (torusMultiplication (a.field w) v),
    torusMultiplication_coe b.ψ v,torusMultiplication_coe (a.field w) v] with y h₁ h₂ h₃ h₄
  change torusMultiplication (a.field w) (torusMultiplication b.ψ v) y =
    torusMultiplication b.ψ (torusMultiplication (a.field w) v) y
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

def budget (A B C J : ℝ) := 1+C^2+C^2*A+J^2*C^2*A+C^2*B

theorem budget_pos (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 < budget A B C J := by
  unfold budget
  positivity

theorem estimates_of_sources [IsProbabilityMeasure μ] (hs : a.Small)
    (hp : a.ProbeCost b C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h₁ : a.SourceCost μ a.input A)
    (h₂ : a.SourceCost μ (a.centered (a.contraction μ)) A)
    (hi : Integrable (fun y => (⟪oneMode,a.X y (a.v y)⟫_ℂ).re) μ)
    (hj : |a.contraction μ| ≤ J / a.i.ε^2)
    (hm : Measurable (fun w => a.X w (a.w (a.contraction μ) w)))
    (hw : Second μ (fun w => a.X w (a.w (a.contraction μ) w)) (B*a.x^2/a.i.ε^4)) :
    a.Estimates b μ J (budget A B C J) := by
  let D := budget A B C J
  have hd : 0 ≤ D := (budget_pos ha hb).le
  have hn : C^2 ≤ D ∧ C^2*A ≤ D ∧ J^2*C^2*A ≤ D ∧ C^2*B ≤ D := by
    have hα : 0 ≤ C^2*A := by positivity
    have hβ : 0 ≤ J^2*C^2*A := by positivity
    have hγ : 0 ≤ C^2*B := by positivity
    unfold D budget
    constructor
    · linarith only [hα,hβ,hγ]
    exact ⟨by linarith only [hβ,hγ,sq_nonneg C],by linarith only [hα,hγ,sq_nonneg C],
      by linarith only [hα,hβ,sq_nonneg C]⟩
  have hg : ‖(a.g:ℂ)‖ = a.g := by rw [Complex.norm_real,Real.norm_of_nonneg a.positive.le]
  have hg₂ : ‖(a.g:ℂ)^2‖ ≤ a.g := by
    rw [norm_pow,hg,sq]
    exact mul_le_of_le_one_left a.positive.le hs.unit
  have hg₃ : ‖(a.g:ℂ)^3‖ ≤ a.g^3 := by rw [norm_pow,hg]
  have hg₄ : ‖(a.g:ℂ)^4‖ ≤ a.g^3 := by
    rw [norm_pow,hg,pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg a.positive.le 3) hs.unit
  have hz {z : ℂ} (h : ‖z‖ ≤ a.g^3) :
      ‖z * (a.contraction μ:ℂ)‖ ≤ a.g^3*(J/a.i.ε^2) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul h hj (abs_nonneg _) (pow_nonneg a.positive.le _)
  let ht := hn.2.1
  let hr := hn.2.2.1
  refine ⟨hd,hi,hj,h₁.linear hs hp ha ht hg.le,h₂.linear hs hp ha ht hg₂,?_,
    h₁.commutator hs hp ha ht hg.le,h₂.commutator hs hp ha ht hg₂,
    h₁.cooled hs hp ha ht hg.le,h₂.cooled hs hp ha ht hg₂,
    h₁.renorm hs hp ha hr (hz hg₃),h₂.renorm hs hp ha hr (hz hg₄),?_⟩
  · apply moment_constant
    have he := a.i.positive
    apply (le_div_iff₀ (by positivity : 0 < a.i.ε^4)).mpr
    exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hp.free 2).trans hn.1)
      hs.free (by positivity) hd
  · simp_rw [interchange]
    refine scalar_map hw ((torusMultiplication b.ψ).continuous.measurable.comp hm)
      hg₃ (fun w => hp.apply _) ?_
    rw [show (a.g^3*C)^2*(B*a.x^2/a.i.ε^4) =
      (C^2*B)*(a.g^6*a.x^2)/a.i.ε^4 by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hn.2.2.2 hs.product (by positivity) hd) (by positivity)

end Critical.Trajectory.FirstContact.Outer.Setup
