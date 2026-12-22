import Critical.JointCellSingle

/-! When the endpoint radius is within a factor two of the source
radius, its normalized entry is itself a single cell. -/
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

open Function
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V : Z → UnitTorusOperator} {N t R ρ A C z : ℝ} {k : ℕ}

theorem close_cell (hr : 0 < ρ) (hrR : ρ ≤ R) (hu : R ≤ 2*ρ)
    (hn : 1 ≤ N) (ha : 0 ≤ A) (hc : 4 ≤ C) (hcost : 64*A ≤ C)
    (ht : 0 < t) (hm : ∀ f, Measurable (fun ω => V ω f))
    (h : Source.Moments μ id (Source.raw ht ∘ V) ρ N A k) (u v : UnitTorus) (z : ℝ) :
    Nonempty (CellsAt μ N (ρ/R) z C k 16 (Point.linear μ V ht R u v)) := by
  let d := (1+|Real.log z|)^16
  let Y := Point.eval ht R u v ∘ V
  let X (ω) := Y ω / d
  let G := envelopeAt (Source.raw ht ∘ V) id ρ u v
  have hR := hr.trans_le hrR
  have hw : ((ρ/R)^2)⁻¹ ≤ C := by
    refine le_trans ?_ hc
    rw [← inv_pow,inv_div,show (4:ℝ) = 2^2 by norm_num]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hr).mpr hu) _
  have hx : Measurable X := (Point.eval_measurable ht R u v hm).div_const _
  refine single_cell (X := X) (by positivity) (by linarith only [hc]) hw hx ?_ ?_
  · intro p hp
    have h₀ (ω) : |X ω| ≤ 64*|G ω| := by
      have hh : |X ω| ≤ |Y ω| :=
        by rw [show X ω = Y ω/d from rfl,abs_div,abs_of_pos (by unfold d; positivity : 0 < d)]
           exact div_le_self (abs_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
      refine hh.trans ?_
      change |R^6*(1+dist u v/R)^16*(physicalHeatSmoothedKernel ht (V ω) (u,v)).re| ≤
        64*|ρ^6*(1+dist u v/ρ)^16*(physicalHeatSmoothedKernel ht (V ω) (u,v)).re|
      rw [abs_mul,abs_mul (ρ^6*_),
        abs_of_nonneg (by positivity : 0 ≤ R^6*(1+dist u v/R)^16),
        abs_of_nonneg (by positivity : 0 ≤ ρ^6*(1+dist u v/ρ)^16),← mul_assoc,← mul_assoc]
      have h₁ : R^6 ≤ 64*ρ^6 :=
        (pow_le_pow_left₀ hR.le hu 6).trans_eq (by rw [mul_pow];norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul h₁
        (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (div_le_div_of_nonneg_left
          dist_nonneg hr hrR)) 16) (by positivity) (by positivity)) (abs_nonneg _)
    obtain ⟨hi,hp⟩ := h u v p hp
    have hl := Real.log_nonneg hn
    have hpN := zero_lt_one.trans_le hn
    have h₁ : Integrable (fun ω => (64:ℝ)^p*|G ω|^p) μ := hi.const_mul _
    have h₂ (ω) : |X ω|^p ≤ (64:ℝ)^p*|G ω|^p :=
      (pow_le_pow_left₀ (abs_nonneg _) (h₀ ω) p).trans_eq (mul_pow _ _ _)
    have h₃ : Integrable (fun ω => |X ω|^p) μ := h₁.mono'
      (hx.abs.pow_const p).aestronglyMeasurable (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ |X ω|^p)]
        exact h₂ ω)
    refine ⟨h₃,(integral_mono h₃ h₁ h₂).trans ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (64:ℝ)^p)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by unfold scalar; positivity) (le_trans ?_ (scalar_mono hn hcost k p)) _
    unfold scalar
    exact le_of_eq (by ring)
  · filter_upwards with ω
    simp only [X,Y,Point.linear,centeredKernelStatistic,integral_div,sub_div,d]

end PointCut
end Critical.Shield.Method
