import Critical.ResidualFourth

/-! Testing the density against a finite Gaussian vector. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance responseFiniteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance responseFiniteTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {W} {D : UnitTorus → Ω → ℝ}

theorem Weight.finite (h : Weight P D a) (ht : Density.Bounds D T)
    (s : Finset I) (Y : I → Ω → ℂ) (hx : ∀ j, LinearTest W (Y j))
    (hm : ∀ j, Measurable (Y j))
    (hb : Stay.Second μ (fun z => ∑ j ∈ s, Y j z • torusOperatorMode 1 j) B) :
    Fourth P (fun z => T z (∑ j ∈ s, Y j z • torusOperatorMode 1 j)) (16*a*B) := by
  let G (y : UnitTorus) (z : Ω) := ∑ j ∈ s, torusOperatorModeFn 1 j y * Y j z
  let V (z : Ω) := ∑ j ∈ s, Y j z • torusOperatorMode 1 j
  have hg : Measurable (Function.uncurry G) :=
    Finset.measurable_sum s fun j _ =>
      ((continuous_unitTorusOperatorModeFn j).measurable.comp measurable_fst).mul
        ((hm j).comp measurable_snd)
  have he (z) : (∫ y, ‖G y z‖^2) = ‖V z‖^2 :=
    (integral_congr_ae ((Density.polynomial_ae s (fun j => Y j z)).fun_comp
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
  have hd := h.total hg hl hi
  have h₀ (z) : ‖T z (V z)‖^2 ≤ ∫ y, D y z*‖G y z‖^2 := by
    refine (ht.action z (V z)).trans_eq (integral_congr_ae ?_)
    filter_upwards [Density.polynomial_ae s (fun j => Y j z)] with y hy
    exact congrArg (fun u : ℂ => D y z*‖u‖^2) hy
  have hsum : Continuous (fun w : I → ℂ => ∑ j ∈ s, w j • torusOperatorMode 1 j) :=
    continuous_finset_sum s fun j _ => (continuous_apply j).smul continuous_const
  have hv : Measurable (fun z => T z (V z)) :=
    measurable_operator_apply_random T ht.meas
      (hsum.measurable.comp (measurable_pi_lambda _ hm))
  simp_rw [he] at hd
  exact fourth_of hd hv h₀
    (mul_le_mul_of_nonneg_left hb.bound (mul_nonneg (by norm_num) h.positive))

end Residual

end Critical.Trajectory.FirstContact.Outer
