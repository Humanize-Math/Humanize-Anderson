import Critical.ResidualDensity

/-! Quadratic units for fourth moments. Using the map u ↦ ‖u‖ u
allows passage to the limit with the second-moment Fatou theorem. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance responseFourthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance responseFourthTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual

def Fourth (P : ProbabilityMeasure Ω) (U : Ω → H) (A : ℝ) :=
  Modulation.Energy P (fun z => ‖U z‖^2) A

theorem fourth_of {a : Ω → ℝ} (h : Modulation.Energy P a A) (hm : Measurable U)
    (hu : ∀ z, ‖U z‖^2 ≤ a z) (hc : A ≤ B) : Fourth P U B := by
  have hh (z) := pow_le_pow_left₀ (sq_nonneg _) (hu z) 2
  have hi : Integrable (fun z => (‖U z‖^2)^2) μ := by
    refine h.int.mono' ((hm.norm.pow_const _).pow_const _).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hh z
  exact ⟨h.pos.trans hc,fun _ => sq_nonneg _,hm.norm.pow_const _,hi,
    (integral_mono hi h.int hh).trans (h.bound.trans (pow_le_pow_left₀ h.pos hc 2))⟩

theorem Fourth.limit {V : ℕ → Ω → H} {C : ℕ → ℝ}
    (hi : ∀ n, Fourth P (V n) (C n)) (hm : Measurable U)
    (hs : ∀ z, Tendsto (fun n => V n z) atTop (𝓝 (U z)))
    (hc : Tendsto C atTop (𝓝 A)) : Fourth P U A := by
  let F (u : H) := (‖u‖:ℂ) • u
  have he (u) : ‖F u‖ = ‖u‖^2 := by
    unfold F
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),sq]
  have hh (n) : Stay.Second μ (fun z => F (V n z)) ((C n)^2) := by
    constructor
    · simp only [he];exact (hi n).int
    · simp only [he];exact (hi n).bound
  have hf : Continuous F := by unfold F;fun_prop
  have ht := Density.second_limit hh (V := fun z => F (U z))
    (.of_forall fun z => (hf.tendsto _).comp (hs z)) (hc.pow 2)
  obtain ⟨h₁,h₂⟩ := ht
  simp only [he] at h₁ h₂
  exact ⟨ge_of_tendsto hc (.of_forall fun n => (hi n).pos),fun _ => sq_nonneg _,
    hm.norm.pow_const _,h₁,h₂⟩

theorem Weight.fixed {D₀ : UnitTorus → Ω → ℝ}
    (h : Weight P D₀ a) (ht : Density.Bounds D₀ T) (f : H) :
    Fourth P (fun z => T z f) (a*‖f‖^2) := by
  let u := fun x => ‖f x‖^2
  have hm : Measurable u := (Lp.stronglyMeasurable f).measurable.norm.pow_const _
  have hi : Integrable u ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)
  have he := Residual.total (F := fun x z => u x*D₀ x z)
    ((hm.comp measurable_fst).mul h.meas) (hi.mul_const a)
    (fun x => (h.base x).scale (sq_nonneg ‖f x‖))
  refine fourth_of he (ht.meas f) (fun z => (ht.action z f).trans_eq ?_) ?_
  · apply integral_congr_ae;filter_upwards with x;exact mul_comm _ _
  · rw [integral_mul_const,mul_comm]
    exact (congrArg (fun x => a*x) (complexL2_integral_norm_sq f)).le

end Residual

end Critical.Trajectory.FirstContact.Outer
