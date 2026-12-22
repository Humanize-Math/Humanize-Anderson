import PaperAlignment.PowerMicroBridge
import PaperAlignment.PowerMicroPotential
import PaperAlignment.PowerPeakModulus
import Critical.TransitFlatResolvent
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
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


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board.Green
local notation "PT" => UnitTorus × UnitTorus

open private paired_ring from Critical.TransitFlatResolvent

def stableCharge (q : Plan β) (M : ℝ) :=
  coldNorm^2*(1+q.setup.potential*M/β)^2

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem field_change_bound (h : s.Room w) (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j)
    (hM : 0 < M) (hτ : Real.exp t^2 ≤ M*s.startTime) (z z' : ℕ → Ω) :
    let a := h.contact hj ht
    ‖a.field z-a.field z'‖ ≤ (1+q.setup.potential*M/β)^2*
      ‖s.potentialAt j w z-s.potentialAt j w z'‖ := by
  intro a
  have hp := a.positive
  have hh := q.beta
  have hP : 0 ≤ q.setup.potential := by
    have := q.setup.nonneg
    have := q.setup.ratio
    unfold Setup.potential
    positivity
  have h₀ := s.startTime_pos
  have he : a.S ≤ M*s.startTime := (h.true_arc_time hj ht).le.trans hτ
  have hv (y : ℕ → Ω) : ‖a.b.V y‖ ≤ q.setup.potential/s.startTime := h.bounded hj (restore W y)
  have hg (y : ℕ → Ω) : ‖a.G y‖ ≤ M*s.startTime/β :=
    (a.solve y).choose_spec.2.trans (div_le_div_of_nonneg_right he hh.le)
  have hunit : ‖(1:Op)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp)
  have h₁ : ‖1-a.b.V z*a.G z‖ ≤ 1+q.setup.potential*M/β := by
    refine (norm_sub_le _ _).trans (add_le_add hunit ((norm_mul_le _ _).trans
      ((mul_le_mul (hv z) (hg z) (norm_nonneg _) (by positivity)).trans_eq ?_)))
    field_simp <;> ring
  have h₂ : ‖1-a.G z'*a.b.V z'‖ ≤ 1+q.setup.potential*M/β := by
    refine (norm_sub_le _ _).trans (add_le_add hunit ((norm_mul_le _ _).trans
      ((mul_le_mul (hg z') (hv z') (norm_nonneg _) (by positivity)).trans_eq ?_)))
    field_simp <;> ring
  have hi := inverse_step (H := a.b.V z'-a.b.V z) (a.inverse z) (a.inverse z') (fun u => by
    rw [a.screened_add,a.screened_add,ContinuousLinearMap.sub_apply]; abel)
  have h₃ : s.potentialAt j w = a.b.V := funext (h.potential j)
  rw [h₃,Contact.field,Contact.field,paired_ring hi]
  refine (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_neg _).le.trans h₁) (norm_nonneg _)))
    h₂ (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem field_peak (h : s.Room w) (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j)
    (hM : 0 < M) (hτ : Real.exp t^2 ≤ M*s.startTime) (z z' : ℕ → Ω) (p : PT) :
    let a := h.contact hj.le ht
    entrySizeRatio a p (Real.exp t) z ≤ entrySizeRatio a p (Real.exp t) z' +
      stableCharge q M*(Real.exp t^2*‖s.potentialAt j w z-s.potentialAt j w z'‖) := by
  intro a
  let f := physicalHeatVector (L:=1) (ratioCold a)
  have hp := a.positive
  have he : a.S = Real.exp t^2 := h.true_arc_time hj.le ht
  have hu : a.S ≤ 1 := h.shot_unit hj ht
  have hc := coldNorm_nonneg
  have hm := h.field_change_bound hj.le ht hM hτ z z'
  dsimp only at hm
  let T := a.field z - a.field z'
  have hg := (show ‖⟪f p.1,T (f p.2)⟫_ℂ‖ ≤ ‖f p.1‖*‖T (f p.2)‖ from norm_inner_le_norm _ _).trans
    (mul_le_mul (cold_norm a hu _) ((T.le_of_opNorm_le hm (f p.2)).trans
      (mul_le_mul_of_nonneg_left (cold_norm a hu _) (by positivity))) (norm_nonneg _) (by positivity))
  have hl := norm_le_norm_add_norm_sub ⟪f p.1,a.field z' (f p.2)⟫_ℂ ⟪f p.1,a.field z (f p.2)⟫_ℂ
  rw [norm_sub_rev,← inner_sub_right,← ContinuousLinearMap.sub_apply] at hl
  refine (mul_le_mul_of_nonneg_left (hl.trans (add_le_add le_rfl hg))
    (by positivity : 0 ≤ Real.exp t^6)).trans_eq ?_
  rw [mul_add]
  refine congrArg₂ (·+·) rfl ?_
  rw [show Real.exp t^6 = a.S^3 by rw [he,←pow_mul],← he]
  unfold stableCharge
  field_simp <;> ring
end Critical.Shield.Method.Vary.Gauge.Room
end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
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


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board Board.Green

theorem finite_stability (m : Method q.setup) {C E : ℝ} (hM : 0 < M) (hd : 0 < d)
    (hC : 0 ≤ C) (hE : 0 ≤ E) :
    ∃ (δ a : ℝ) (K : ℕ), 0 < δ ∧ 0 < a ∧ ∀ {A : ℝ} {s : Gauge W φ m B A} {j : ℕ} {t : ℝ}
      {x : State} (h : s.Room (-A,x,0)), j < s.grid.k → t ∈ s.grid.arc j →
      Real.exp t^2 ≤ M*s.startTime →
      j ≤ K ∧ δ*Real.exp t ≤ a*Real.sqrt s.startTime ∧
        stableCharge q M*(Real.exp t^2*(historyCharge m C E j*a^2/s.startTime)) ≤ d/2 := by
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt M (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  let G := stableCharge q M*(M*historyCharge m C E K)
  have ht : Tendsto (fun a : ℝ => G*a^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((continuous_const.mul (continuous_id.pow 2) :
      Continuous (fun a : ℝ => G*a^2)).continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  obtain ⟨a,ha,h₀⟩ := ((ht.eventually (gt_mem_nhds (half_pos hd))).and self_mem_nhdsWithin).exists
  have h₁ : 0 < a := h₀
  refine ⟨a/Real.sqrt M,a,K,by positivity,h₁,?_⟩
  intro A s j t x h hj ht hτ
  have hj' := (h.finite_steps hj ht hK hτ).le
  have he := s.startTime_pos
  refine ⟨hj',?_,?_⟩
  · have hr : Real.exp t ≤ Real.sqrt M*Real.sqrt s.startTime := by
      rw [← Real.sqrt_mul hM.le,Real.le_sqrt (Real.exp_pos _).le (by positivity)]
      exact hτ
    refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ a/Real.sqrt M)).trans_eq ?_
    field_simp;ring
  have hm := q.setup.nonneg
  have hn := jitter_nonneg
  have hA := amplification_nonneg m
  have hu : 0 ≤ historyCharge m C E j := by unfold historyCharge; positivity
  have hf : 0 ≤ stableCharge q M := by unfold stableCharge; positivity
  calc
    _ ≤ stableCharge q M*(M*s.startTime*(historyCharge m C E K*a^2/s.startTime)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hτ (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (historyCharge_mono hC hE m hj') (sq_nonneg _)) he.le)
        (by positivity) (by positivity)) hf
    _ = G*a^2 := by unfold G; field_simp <;> ring
    _ ≤ _ := ha.le
end Critical.Shield.Method.Vary.Gauge.Room
end
