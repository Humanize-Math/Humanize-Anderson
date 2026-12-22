import Critical.BornDensity

/-! Testing the actual perturbation on any finite linear-Gaussian
Fourier sum. The cells supporting the perturbation may be random. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance densityActionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward
namespace Density
local notation "ν" => (volume : Measure UnitTorus)
variable {W} {D : UnitTorus → Ω → ℝ} {T : Ω → UnitTorusOperator} {B : ℝ}

attribute [local instance] Critical.fourier_separable

theorem Small.finite (h : Small P D a) (ht : Bounds D T)
    (s : Finset I) (Y : I → Ω → ℂ) (hx : ∀ j, LinearTest W (Y j))
    (hm : ∀ j, Measurable (Y j))
    (hb : Stay.Second μ (fun z => ∑ j ∈ s, Y j z • torusOperatorMode 1 j) B) :
    Stay.Second μ (fun z => T z (∑ j ∈ s, Y j z • torusOperatorMode 1 j)) (3*a*B) := by
  let G (y : UnitTorus) (z : Ω) := ∑ j ∈ s, torusOperatorModeFn 1 j y * Y j z
  let V (z : Ω) := ∑ j ∈ s, Y j z • torusOperatorMode 1 j
  have hg : Measurable (Function.uncurry G) :=
    Finset.measurable_sum s fun j _ =>
      ((continuous_unitTorusOperatorModeFn j).measurable.comp measurable_fst).mul
        ((hm j).comp measurable_snd)
  have he (z) : (∫ y, ‖G y z‖^2) = ‖V z‖^2 :=
    (integral_congr_ae ((polynomial_ae s (fun j => Y j z)).fun_comp
      (fun x => ‖x‖^2)).symm).trans (complexL2_integral_norm_sq _)
  have hi : Integrable (fun p : UnitTorus × Ω => ‖G p.1 p.2‖^2) (Measure.prod ν μ) := by
    refine (integrable_prod_iff' (hg.norm.pow_const 2).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with z
      have hh : Continuous (fun y => ‖G y z‖^2) :=
        (continuous_finset_sum s (fun j _ =>
          (continuous_unitTorusOperatorModeFn j).mul continuous_const)).norm.pow 2
      exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · refine hb.integrable.congr ?_
      filter_upwards with z
      change ‖V z‖^2 = _
      rw [← he z]
      exact integral_congr_ae (.of_forall fun y => (Real.norm_of_nonneg (sq_nonneg _)).symm)
  have hl (y) : LinearTest W (G y) := LinearTest.sum s (U := fun j z =>
    torusOperatorModeFn 1 j y * Y j z) (fun j => (hx j).mul _)
  obtain ⟨hd,hbound⟩ := h.energy hg hl hi
  have h₀ (z) : ‖T z (V z)‖^2 ≤ ∫ y, D y z*‖G y z‖^2 := by
    refine (ht.action z (V z)).trans_eq (integral_congr_ae ?_)
    filter_upwards [polynomial_ae s (fun j => Y j z)] with y hy
    exact congrArg (fun u : ℂ => D y z*‖u‖^2) hy
  have hsum : Continuous (fun w : I → ℂ => ∑ j ∈ s, w j • torusOperatorMode 1 j) :=
    continuous_finset_sum s fun j _ => (continuous_apply j).smul continuous_const
  have hv : Measurable (fun z => T z (V z)) :=
    measurable_operator_apply_random T ht.meas
      (hsum.measurable.comp (measurable_pi_lambda _ hm))
  have hi' : Integrable (fun z => ‖T z (V z)‖^2) μ := by
    refine hd.mono' (hv.norm.pow_const 2).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h₀ z
  simp_rw [he] at hbound
  exact ⟨hi',(integral_mono hi' hd h₀).trans (hbound.trans
    (mul_le_mul_of_nonneg_left hb.bound (mul_nonneg (by norm_num) h.positive)))⟩

end Density
end Critical.Trajectory.FirstContact.Outer
