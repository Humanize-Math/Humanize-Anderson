import Critical.TangentQuarticTarget
import Critical.ContactEighthDual
import Critical.ContactEighthTail
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticRestrictedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticRestrictedProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Stay Trajectory.FirstContact.Contact Alarm.OffBall.Source
variable [IsProbabilityMeasure μ] {a₁ D c : ℝ} {Y : Z → UnitTorusOperator}

theorem restricted_moment (hw : 0 < w) (hc : 0 ≤ C) (hb : 0 < b) (hd : 0 < d)
    (h₁ : d ≤ D) (hm : ∀ f, Measurable (fun u => Y u f))
    {ht : 0 < t} (hk : ∀ u, KernelCost ht w C b (Y u))
    (hp : SmallPoints μ Y ht w M d D (1/b) c) (x v : UnitTorus)
    (E : Set Z) (_he : MeasurableSet E) :
    (∫ u in E, (w^6*‖physicalHeatSmoothedKernel ht (Y u) (x,v)‖)^58 ∂μ) ≤
      μ.real E*((1+C)*d)^58 + Real.exp (-(c*M*d^2))*C^58 := by
  let f (u : Z) := w^6*‖physicalHeatSmoothedKernel ht (Y u) (x,v)‖
  have hf (u) : 0 ≤ f u ∧ f u ≤ C := ⟨by unfold f; positivity,
    (hk u x v).trans (mul_le_of_le_one_right hc (edge_le_one hb hw _ _))⟩
  let H := {u | (1+C)*d < f u}
  have hh : MeasurableSet H := by
    have hm' : Measurable (fun u => physicalHeatSmoothedKernel ht (Y u) (x,v)) :=
      (innerSL ℂ (physicalHeatVector ht x)).measurable.comp (hm _)
    exact measurableSet_lt measurable_const (measurable_const.mul hm'.norm)
  have he' : μ.real H ≤ Real.exp (-(c*M*d^2)) := by
    by_cases h : dist x v/w ≤ 1/b*(1+|Real.log d|)
    · refine (measureReal_mono ?_).trans (hp d ⟨le_rfl,h₁⟩ x v h)
      intro u hu
      change (1+C)*d < f u at hu
      have hv : 1 ≤ (1+dist x v/w)^16 :=
        one_le_pow₀ (le_add_of_nonneg_right (by positivity))
      change 3*d/4 < w^6*(1+dist x v/w)^16*‖physicalHeatSmoothedKernel ht (Y u) (x,v)‖
      rw [mul_right_comm]
      exact (lt_of_le_of_lt (by linarith only [hd,mul_nonneg hc hd.le]) hu).trans_le
        (le_mul_of_one_le_right (hf u).1 hv)
    · have h₀ : H = ∅ := by
        refine Set.Subset.antisymm ?_ (Set.empty_subset _)
        intro u hu
        have hv : OffBall.Source.edge b w x v ≤ d := by
          have hd' := mul_le_mul_of_nonneg_left (not_le.mp h).le hb.le
          rw [← mul_assoc,mul_one_div_cancel hb.ne',one_mul] at hd'
          rw [OffBall.Source.edge,← Real.le_log_iff_exp_le hd]
          linarith only [hd',neg_le_abs (Real.log d)]
        exact (not_lt.mpr ((hk u x v).trans
          (mul_le_mul (le_add_of_nonneg_left zero_le_one) hv (Real.exp_pos _).le
            (by positivity)))) hu
      rw [h₀,measureReal_empty]
      exact (Real.exp_pos _).le
  have hi : Integrable (fun _ : Z => ((1+C)*d)^58) (μ.restrict E) := integrable_const _
  have hj : Integrable (H.indicator fun _ : Z => C^58) (μ.restrict E) :=
    (integrable_const _).indicator hh
  refine (integral_mono_of_nonneg (.of_forall fun u => pow_nonneg (hf u).1 _)
    (hi.add hj) (.of_forall fun u => ?_)).trans ?_
  · rw [Pi.add_apply]
    by_cases hu : u ∈ H
    · rw [Set.indicator_of_mem hu]
      exact (pow_le_pow_left₀ (hf u).1 (hf u).2 58).trans
        (le_add_of_nonneg_left (pow_nonneg (mul_nonneg (by positivity) hd.le) _))
    · rw [Set.indicator_of_not_mem hu,add_zero]
      exact pow_le_pow_left₀ (hf u).1 (le_of_not_gt hu) 58
  rw [integral_add' hi hj,setIntegral_const,smul_eq_mul,integral_indicator hh,setIntegral_const,
    smul_eq_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hc 58))
  rw [Measure.real,Measure.restrict_apply hh]
  exact (measureReal_mono (inter_subset_left : H ∩ E ⊆ H)).trans he'

theorem restricted_contraction {F : Z → UnitTorusL2} {p q : UnitTorus → UnitTorusL2}
    (contract : ∀ f : UnitTorusL2, ∀ {D : ℝ}, 0 ≤ D →
      (∀ x, ‖⟪q x,f⟫_ℂ‖ ≤ D) → ∀ v, ‖⟪p v,f⟫_ℂ‖ ≤ D)
    (hm : Measurable F) (h : ∀ z, ‖F z‖ ≤ C) (hc : 0 ≤ C)
    (hA : 0 ≤ A) {E : Set Z} (he : MeasurableSet E)
    (hp : ∀ x, (∫ z in E, ‖⟪q x,F z⟫_ℂ‖^58 ∂μ) ≤ A)
    (v : UnitTorus) : (∫ z in E, ‖⟪p v,F z⟫_ℂ‖^58 ∂μ) ≤ A := by
  have hh (z) : ‖E.indicator F z‖ ≤ C := by
    by_cases hz : z ∈ E
    · simpa only [indicator_of_mem hz] using h z
    · simpa only [indicator_of_not_mem hz,norm_zero] using hc
  have H (u : UnitTorusL2) :
      (∫ z, ‖⟪u,E.indicator F z⟫_ℂ‖^58 ∂μ) = ∫ z in E, ‖⟪u,F z⟫_ℂ‖^58 ∂μ := by
    rw [←integral_indicator he]
    exact integral_congr_ae (.of_forall (fun z => by by_cases hz : z ∈ E <;> simp [hz]))
  rw [←H]
  exact Trajectory.FirstContact.Contact.Dual.transfer_vectors contract (hm.indicator he) hh hA (fun x => (H _).trans_le (hp x)) v


end Critical.Shield.Spatial.Quartic
