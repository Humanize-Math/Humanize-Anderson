import Critical.SpatialRestartFourthGap

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticDropFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

variable (μ f)
local notation "μ₀" => (μ : Measure UnitTorus)

theorem drop :
    osc μ f ≤ 4*(mass f - mass (average μ f)) ∧
    ∀ ε : ℝ, 0 ≤ ε → ε*(mass f-mass (average μ f)) ≤
      ε^2*(mass f+mass (average μ f)) + 8*osc μ f := by
  let m := (μ₀).prod ν
  let U (p : UnitTorus × UnitTorus) := f (p.2-p.1)
  let V (p : UnitTorus × UnitTorus) := average μ f p.2
  have hU : Continuous U := by unfold U;fun_prop
  have hV : Continuous V := by unfold V;fun_prop
  have he : Integrable (fun p => ‖U p - V p‖^4) m := ci (by fun_prop)
  have hc : Integrable (fun p => fourth (U p) (V p)) m :=
    ci (by simp_rw [fourth_expand];fun_prop)
  have h₁ : Integrable (fun p => ‖U p‖^4) m := ci (by fun_prop)
  have h₂ : Integrable (fun p => ‖V p‖^4) m := ci (by fun_prop)
  have hi : (∫ p, ‖U p - V p‖^4 ∂m) = osc μ f := integral_prod _ he
  have hj : (∫ p, fourth (U p) (V p) ∂m) = mass f - mass (average μ f) :=
    (integral_prod _ hc).trans (corrected μ f)
  have hu : (∫ p, ‖U p‖^4 ∂m) = mass f := (integral_prod _ h₁).trans (conserve μ f)
  have hv : (∫ p, ‖V p‖^4 ∂m) = mass (average μ f) := by
    refine (integral_prod _ h₂).trans ?_
    change (∫ _ : UnitTorus, mass (average μ f) ∂μ₀) = _
    simp [Measure.real]
  constructor
  · rw [←hi,←hj,←integral_const_mul]
    exact integral_mono he (hc.const_mul _) (fun p => fourth_lower _ _)
  intro ε hε
  have hsum : Integrable (fun p => ‖U p‖^4 + ‖V p‖^4) m := h₁.add h₂
  rw [←hj,←hi,←hu,←hv,←integral_add h₁ h₂,←integral_const_mul,←integral_const_mul,
    ←integral_const_mul,←integral_add (hsum.const_mul _) (he.const_mul _)]
  exact integral_mono (hc.const_mul _) ((hsum.const_mul _).add (he.const_mul _))
    (fun p => fourth_upper _ _ hε)

theorem mass_average : mass (average μ f) ≤ mass f := by
  linarith only [osc_nn μ f,(drop μ f).1]

theorem osc_average (ρ : Law) : osc μ (average ρ f) ≤ osc μ f := by
  have hi (g : Field) : Integrable (fun z => mass (translate z g - average μ g)) μ₀ := by
    have he : Integrable (fun p : UnitTorus × UnitTorus =>
        ‖g (p.2-p.1) - average μ g p.2‖^4) ((μ₀).prod ν) := ci (by fun_prop)
    exact he.integral_prod_left
  refine integral_mono (hi _) (hi _) fun z => ?_
  change mass (translate z (average ρ f) - average μ (average ρ f)) ≤ _
  rw [avg_comm,←avg_translate,←avg_sub]
  exact mass_average _ _

end Critical.Shield.Spatial.Quartic
