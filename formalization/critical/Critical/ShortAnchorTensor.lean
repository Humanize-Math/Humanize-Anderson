import Critical.ShortAnchorPermute

/-! Identification with the physical, unscaled cumulant tensor.
Centering is performed slot by slot at a fixed positive cutoff. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "e₀" => y.heated hw h₁ z
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "r₀" => y.rawDensity hw h₁ z (μ₀)
local notation "f₀" => preProfile hw h₁ z


namespace Ordered
open Alarm.Mass
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {n : ℕ}

private theorem center {F : Fin n → X → ℂ} {B : ℝ} (hn : 2 ≤ n)
    (h : ∀ i, CBound (F i) B) (c : Fin n → ℂ) :
    uvOrderedCumulant μ (fun i u => F i u - c i) = uvOrderedCumulant μ F := by
  classical
  refine uvOrderedCumulant_sub_const (by simpa using hn) _ _ ?_
  intro j p b
  refine Force.bounded_product μ (f := fun (i : UVDependentBlock p b) u =>
    if j i.1 then F i.1 u else -c i.1) ?_
  intro i
  by_cases hj : j i.1 = true
  · simp only [hj,if_true]
    exact ⟨B,h _⟩
  · simp only [hj,if_false]
    exact ⟨_,measurable_const,norm_nonneg _,fun _ => le_rfl⟩

private theorem meas_slot {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {F : X → E → ℝ} (h : Measurable (Function.uncurry F)) (p : E) :
    Measurable (fun x => F x p) :=
  h.comp (measurable_id.prodMk (measurable_const (a := p)))

private theorem fixed (d : Random X) (hd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖d.V u‖ ≤ C)
    (hr : ∀ u, Seed.PreservesReal (d.V u)) (hn : 2 ≤ n) (p : Nodes n) :
    uvOrderedCumulant μ (fun i => sample (physicalDensity hw μ d hd) (atEnd p i)) =
      uvOrderedCumulant μ (fun i u =>
        physicalHeatSmoothedKernel (smoothing_pos hw) (d.V u) (atEnd p i)) := by
  let F (i : Fin n) (u : X) := physicalHeatSmoothedKernel (smoothing_pos hw) (d.V u) (atEnd p i)
  let c (i : Fin n) := (averageField hw μ d (atEnd p i) : ℂ)
  obtain ⟨C,hC,hb⟩ := field_bound hw d hd
  have he (i : Fin n) (u : X) : (field hw (d.V u) (atEnd p i):ℂ) = F i u :=
    physicalHeatSmoothedKernel_real_of_conjugation (smoothing_pos hw) _ (hr u) _ _
  have hf (i : Fin n) : CBound (F i) C := by
    refine ⟨?_,hC,fun u => ?_⟩
    · have hme : Measurable (fun u => field hw (d.V u) (atEnd p i)) :=
        meas_slot (field_meas hw d) (atEnd p i)
      rw [← show (fun u => (field hw (d.V u) (atEnd p i):ℂ)) = F i from funext (he i)]
      exact Complex.continuous_ofReal.measurable.comp hme
    · rw [← he,Complex.norm_real]
      exact hb u _
  refine Eq.trans ?_ (center hn hf c)
  apply congrArg (uvOrderedCumulant μ)
  funext i u
  change ((field hw (d.V u) (atEnd p i)-averageField hw μ d (atEnd p i):ℝ):ℂ) = F i u - c i
  rw [Complex.ofReal_sub,he]

variable {x : ℝ} {V : Ω × ℝ → UnitTorusOperator}

theorem identify (hr : y.RealField) (he : w = Real.exp x)
    (hV : ∀ u, (d₀).V u = ((w^2:ℝ):ℂ) • V u) (hn : 2 ≤ n) (p : Nodes n) :
    uvOrderedCumulant (μ₀) (fun i => sample (r₀) (atEnd p i)) =
      ((w^(2*n):ℝ):ℂ) * Force.tensor (μ₀) V x p := by
  refine (fixed (μ := μ₀) hw (d₀) (y.V_bound hw h₁ z) (hr.field hw h₁ z) hn p).trans ?_
  have h (i : Fin n) (u : Ω × ℝ) :
      physicalHeatSmoothedKernel (smoothing_pos hw) ((d₀).V u) (atEnd p i) =
      ((w^2:ℝ):ℂ) * physicalHeatSmoothedKernel (Force.peeling x) (V u) (atEnd p i) := by
    rw [hV,physicalHeatSmoothedKernel,ContinuousLinearMap.smul_apply,inner_smul_right]
    subst w
    rfl
  simp_rw [h]
  rw [uvOrderedCumulant_mul_slots,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Complex.ofReal_pow,← pow_mul]
  rfl

end Ordered
end Critical.ShortTest.ShortAt
