import Critical.JointCellMoment

/-! At the last scales no independence is needed. A second heat
average of a single cell preserves its unweighted moments. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source

open Function Arc
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V : Z → UnitTorusOperator} {N t s R ρ A C z K : ℝ} {k : ℕ}

theorem close_smooth (hr : 0 < ρ) (hrR : ρ ≤ R) (hu : R ≤ 2*ρ)
    (hn : 1 ≤ N) (ha : 0 ≤ A) (hc : 4 ≤ C) (hcost : 64*(1+K)^16*A ≤ C)
    (ht : 0 < t) (hs : 0 < s) (hts : t ≤ s) (hm : ∀ f, Measurable (fun ω => V ω f))
    (h : Source.Moments μ id (Source.raw ht ∘ V) ρ N A k) (v : UnitTorus) (z : ℝ)
    (hv : ‖v‖/R ≤ K*(1+|Real.log z|)) :
    Nonempty (CellsAt μ N (ρ/R) z C k 16 (Point.linear μ V hs R 0 v)) := by
  let d := (1+|Real.log z|)^16
  let Y := Point.eval hs R 0 v ∘ V
  let X (ω) := Y ω / d
  have hR := hr.trans_le hrR
  have hw : ((ρ/R)^2)⁻¹ ≤ C := by
    refine le_trans ?_ hc
    rw [← inv_pow,inv_div,show (4:ℝ) = 2^2 by norm_num]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hr).mpr hu) _
  have hx : Measurable X := (Point.eval_measurable hs R 0 v hm).div_const _
  refine single_cell (X := X) (by positivity) (by linarith only [hc]) hw hx ?_ ?_
  · intro p hp
    have hl := Real.log_nonneg hn
    have hN := zero_lt_one.trans_le hn
    have hA : 0 ≤ scalar A N k p := by unfold scalar; positivity
    have hh (u w) : Moment μ p
        (fun z => ρ^6*(physicalHeatSmoothedKernel ht (V z) (u,w)).re) (scalar A N k p) := by
      have hh' : Moment μ p (envelopeAt (Source.raw ht ∘ V) id ρ u w) (scalar A N k p) :=
        h u w p hp
      have hf : Measurable (fun z => ρ^6*(physicalHeatSmoothedKernel ht (V z) (u,w)).re) :=
        (Complex.continuous_re.measurable.comp
          ((innerSL ℂ (physicalHeatVector ht u)).measurable.comp
            (hm (physicalHeatVector ht w)))).const_mul _
      have ht' := hh'.dom zero_le_one hf (fun z => by
        let F := (physicalHeatSmoothedKernel ht (V z) (u,w)).re
        change |ρ^6*F| ≤ 1*|ρ^6*(1+dist u w/ρ)^16*F|
        rw [one_mul,abs_mul,abs_mul (ρ^6*_),
          abs_of_nonneg (by positivity : 0 ≤ ρ^6),
          abs_of_nonneg (by positivity : 0 ≤ ρ^6*(1+dist u w/ρ)^16)]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))) (abs_nonneg _))
      rwa [one_mul] at ht'
    have h₀ : Moment μ p
        (fun z => ρ^6*(physicalHeatSmoothedKernel hs (V z) (0,v)).re) (scalar A N k p) := by
      have hb := integral_abs_physicalHeatSmoothedKernel_re_resmooth_pow_le
        (μ := μ) (sub_nonneg.mpr hts) ht V hm (ρ^6) 0 v hA hp hh
      simp only [sub_add_cancel] at hb
      exact hb
    have hc' : 0 ≤ 64*(1+K)^16 := by positivity
    refine (h₀.dom hc' hx ?_).mono (by positivity) (le_trans ?_ (scalar_mono hn hcost k p))
    · intro z'
      have h₁ : R^6 ≤ 64*ρ^6 :=
        (pow_le_pow_left₀ hR.le hu 6).trans_eq (by rw [mul_pow];norm_num)
      have h₂ : (1+‖v‖/R)/(1+|Real.log z|) ≤ 1+K := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hv,abs_nonneg (Real.log z)]
      let F := (physicalHeatSmoothedKernel hs (V z') (0,v)).re
      change |R^6*(1+dist 0 v/R)^16*F/d| ≤ 64*(1+K)^16*|ρ^6*F|
      rw [dist_zero_left,abs_div,abs_of_pos (by unfold d; positivity : 0 < d),
        abs_mul,abs_mul (ρ^6),abs_of_nonneg (by positivity : 0 ≤ ρ^6),
        abs_of_nonneg (by positivity : 0 ≤ R^6*(1+‖v‖/R)^16)]
      have h₃ := mul_le_mul_of_nonneg_right
        (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ 16) (by positivity) (by positivity))
        (abs_nonneg F)
      rw [div_pow] at h₃
      unfold d
      calc
        _ = R^6*((1+‖v‖/R)^16/(1+|Real.log z|)^16)*|F| := by ring
        _ ≤ _ := h₃.trans_eq (by ring)
    · unfold scalar
      exact le_of_eq (by ring)
  · filter_upwards with ω
    simp only [X,Y,Point.linear,centeredKernelStatistic,integral_div,sub_div,d]

end PointCut
end Critical.Shield.Method
