import PaperAlignment.PowerMicroSquared
import PaperAlignment.PowerMicroTrigger
import Critical.AnnulusHistory

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Tangent.Even
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem activation_cost (q : Plan β) (n : ℕ) :
    ∀ᶠ A : ℝ in atTop, Real.exp (-(β/2)*A) ≤ (1/Real.sqrt A)^(2*n) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (β/2) (half_pos q.beta)).eventually
      (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with A ha he
  rw [div_pow,one_pow,pow_mul,Real.sq_sqrt ha.le,le_div_iff₀ (by positivity),mul_comm]
  simpa only [Real.rpow_natCast] using he

def maskComplex (h : s.Room w) (j : ℕ) (z : ℕ → Ω) :=
  (Complex.ofRealCLM.compLeftContinuousCompact UnitTorus) (h.mask j z)

theorem maskComplex_meas (h : s.Room w) (j : ℕ) :
    StronglyMeasurable (h.maskComplex j) :=
  (Complex.ofRealCLM.compLeftContinuousCompact UnitTorus).continuous.comp_stronglyMeasurable
    (h.mask_meas j)

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem mask_moment {x : State} (h : s.Room (-A,x,0)) {R T : ℝ}
    (hx : Trajectory.Body.Safe β J A x) (hi : Inward (s.sample x) P R T)
    (ht : Through (s.sample x) P (-β*A) R) (hj : j < s.grid.k)
    {n : ℕ} (hn : n ≠ 0) (hcost : Real.exp (-(β/2)*A) ≤ (1/Real.sqrt A)^(2*n))
    (y : UnitTorus) :
    Bound ν₀ (2*n) (fun z => h.maskComplex j z y) (1/Real.sqrt A) := by
  classical
  let i := (s.grid.tiles j).label y
  let E := h.alarmCell j i
  have he : MeasurableSet E := m.readMask_meas W φ h.data.i s.grid B
    h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 j i
  have hp : (ν₀).real E ≤ (1/Real.sqrt A)^(2*n) := by
    refine (measureReal_mono ?_).trans ((expanded_price h hx hi ht hj i).trans hcost)
    intro z hz
    refine ⟨z,hz,?_⟩
    rw [sub_self,norm_zero,mul_zero]
    exact gateWidth_pos m
  have hm := (show Continuous (fun u : C(UnitTorus,ℂ) => u y) from continuous_id.eval continuous_const).comp_stronglyMeasurable (h.maskComplex_meas j)
  have he' : Bound ν₀ (2*n) (E.indicator (fun _ => (1:ℝ))) (1/Real.sqrt A) := by
    have hu : ∀ z, ‖E.indicator (fun _ => (1:ℝ)) z‖^(2*n) = E.indicator (fun _ => (1:ℝ)) z := by
      intro z
      by_cases hz : z ∈ E <;> simp [hz,show 2*n ≠ 0 by omega]
    refine Bound.of_moment (by omega) (by positivity)
      (measurable_const.indicator he).aestronglyMeasurable ?_ ?_
    · simp_rw [hu]
      exact (integrable_const (1:ℝ) (μ:=ν₀)).indicator he
    simp_rw [hu]
    rw [integral_indicator he,setIntegral_const,smul_eq_mul,mul_one]
    exact hp
  refine he'.major hm.aestronglyMeasurable ?_
  filter_upwards with z
  change ‖((h.mask j z y):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs]
  by_cases hz : z ∈ E
  · have hh := m.range W s.grid h.symbol ⌊A⌋₊ j (h.stage j) (restore W z) y
    rw [Set.indicator_of_mem hz,norm_one,abs_of_nonneg (show 0 ≤ h.mask j z y from hh.1)]
    exact hh.2
  have h₀ : h.mask j z y = 0 := by
    apply Classical.byContradiction
    intro ht'
    apply hz
    rw [show E = h.alarmCell j i from rfl,h.alarmCell_eq]
    exact ⟨y,rfl,ht'⟩
  rw [h₀,abs_zero]
  exact norm_nonneg _
end Critical.Shield.Method.Vary.Gauge.Room
end
