import Critical.TransitHeatTranslate
import Critical.TransitHeatEvent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatBilinearInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset


variable {Y : Type} [MeasurableSpace Y] {δ : ℝ} (a b : Contact Y δ) (z : Y)
    {τ M E F R H : ℝ} {hτ : 0 < τ}

def pulse (x : UnitTorus) : UnitTorusL2 :=
  (a.S:ℂ) • physicalHeatVector (L := 1) (warm_pos a.positive) x

def reading (T : UnitTorusOperator) (x : UnitTorus × UnitTorus) :=
  a.S * ‖⟪pulse a x.1,T (pulse a x.2)⟫_ℂ‖

theorem reading_nonneg (T : UnitTorusOperator) (x : UnitTorus × UnitTorus) :
    0 ≤ reading a T x := mul_nonneg a.positive.le (norm_nonneg _)

theorem reading_sq (T : UnitTorusOperator) (x : UnitTorus × UnitTorus) :
    (reading a T x)^2 = power a T x := by
  rw [reading,pulse,pulse,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg a.positive.le]
  unfold power physicalHeatSmoothedKernel
  ring

/-- Exact restart on a fractional terminal step, followed by two independent
spatial windows. The update need only be small on the right solution. -/
theorem bilinear (he : a.b.ref.D = b.b.ref.D) {x : UnitTorus × UnitTorus}
    (hR : 0 < R)
    (hu : Tight hτ x.1 R M E (returned a b z (pulse a x.1)))
    (hv : Tight hτ x.2 R M E (returned a b z (pulse a x.2)))
    (hf : ‖a.G z (pulse a x.1)‖ ≤ F)
    (v : State) (V U : UnitTorusOperator) (hV : ‖(V-U) (a.G z (pulse a x.2))‖ ≤ H) :
    let T := sandwich b z v U
    let L := localEnergy hτ (T * leg (x.2-x.1)) x.1 R
    reading a (sandwich a z v V) x ≤
      a.S/a.base^2*(b.base^2*(Real.sqrt L*M^2 + ‖T‖*(E*(2*M+E)))+F*H) := by
  intro T L
  have hr := congrArg norm (restart a b z he v V U (pulse a x.1) (pulse a x.2))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hr
  have hp := sq_pos_of_pos a.base_pos
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (hr.le.trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_))) (div_nonneg a.positive.le hp.le))
  · unfold reading
    rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hu.rectangle hv hR T) (sq_nonneg _)
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul hf hV
      (norm_nonneg _) ((norm_nonneg _).trans hf))

theorem rectangle_cost {μ : Measure Y} [IsFiniteMeasure μ] {T : Y → UnitTorusOperator}
    (hs : AEStronglyMeasurable T μ) {D : ℝ}
    (he : ∀ x, Cost μ (fun z => power a (T z) x) D)
    (c d : UnitTorus) (hR : 0 < R) :
    Cost μ (fun z => localEnergy (warm_pos a.positive) (T z * leg (d-c)) c R)
      ((8*R)^4*D/a.S^3) := by
  have hm : AEStronglyMeasurable (fun z => T z * leg (d-c)) μ :=
    hs.mul aestronglyMeasurable_const
  have hy (x : UnitTorus × UnitTorus) :
      (fun z => power a (T z * leg (d-c)) x) = fun z => power a (T z) (x.1,d-c+x.2) := by
    funext y
    rw [power,leg_kernel]
    rfl
  have hc := local_cost a hm (D := D) (.of_forall fun x => by rw [hy]; exact he _) c hR
  have hp := a.positive
  constructor
  · have hm := hc.1.const_mul (a.S^6)⁻¹
    exact hm.congr (.of_forall fun _ => inv_mul_cancel_left₀ (by positivity) _)
  · have hm := hc.2
    rw [integral_const_mul] at hm
    rw [div_pow,← pow_mul,le_div_iff₀' (by positivity)]
    exact hm

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
