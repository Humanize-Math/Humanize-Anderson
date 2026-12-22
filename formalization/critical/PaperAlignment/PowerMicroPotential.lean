import PaperAlignment.PowerMicroUpdate
import PaperAlignment.PowerMicroBarePrice
import PaperAlignment.PowerMicroDelay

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

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem potential_bound {x : State} (h : s.Room (-A,x,0)) {R T : ℝ}
    (hx : Trajectory.Body.Safe β J A x) (hi : Inward (s.sample x) P R T)
    (ht : Through (s.sample x) P (-β*A) R) (hj : j ≤ s.grid.k)
    {n : ℕ} (hn : n ≠ 0) (hcost : Real.exp (-(β/2)*A) ≤ (1/Real.sqrt A)^(2*n))
    {D : ℝ} (hD : 0 ≤ D) (hJ : 0 ≤ J) (ha : 1 ≤ A)
    (hd : ∀ y, ‖initialNoiseTest φ h.data.i.positive y‖ ≤ D/h.data.i.ε^2)
    (u : UV) :
    Bound ν₀ (2*n) (fun z => s.potentialAt j (-A,x,0) z u)
      (‖u‖*((barePrice n D J + j*q.setup.M)/(Real.sqrt A*s.startTime))) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact h.bare_bound hx hn hD hJ ha hd u
  | succ j ih =>
    have hm := h.update_bound hj hn (h.mask_moment hx hi ht hj hn hcost) u
    have hu := (ih (Nat.le_of_succ_le hj)).add hm (by omega)
    simp_rw [h.evolve,ContinuousLinearMap.add_apply]
    apply hu.mono
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem finite_steps (h : s.Room w) (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j)
    {K : ℕ} (hK : M < (1+q.setup.g)^K) (hτ : Real.exp t^2 ≤ M*s.startTime) :
    j < K := by
  have he : s.grid.t j ≤ Real.exp t^2 :=
    (h.shot_before hj ht).trans_eq (h.true_arc_time hj.le ht)
  by_contra! hle
  have hh := hK.trans_le (pow_le_pow_right₀ (le_add_of_nonneg_right q.setup.ratio.le) hle)
  exact (not_le.mpr (mul_lt_mul_of_pos_right hh s.startTime_pos))
    ((mesh_geometric s hj).le.trans (he.trans hτ))

theorem potential_finite (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ) (hJ : 0 ≤ J)
    {n : ℕ} (hn : n ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {R T : ℝ},
      Trajectory.Body.Safe β J A x → Inward (s.sample x) P R T →
      Through (s.sample x) P (-β*A) R →
      ∀ {j : ℕ} {t : ℝ}, j < s.grid.k → t ∈ s.grid.arc j → Real.exp t^2 ≤ M*s.startTime →
      ∀ u : UV, Bound ν₀ (2*n) (fun z => s.potentialAt j (-A,x,0) z u)
        (‖u‖*(C/(Real.sqrt A*s.startTime))) := by
  obtain ⟨D,hD,hfoo⟩ := φ.exists_initialNoiseTest_scale
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt M (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  have hM := q.setup.nonneg
  have hd : 0 ≤ D := by linarith
  refine ⟨barePrice n D J + K*q.setup.M,by unfold barePrice; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),activation_cost q n,
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))] with A ha hcost he
  intro s x h R T hx hi ht j t hj hy hτ u
  have hl : h.data.i.length = A := by rw [data,record_length];simp
  rw [← hl,show Real.exp h.data.i.length = 1/h.data.i.ε from Real.exp_log
    (one_div_pos.mpr h.data.i.positive),lt_div_iff₀ h.data.i.positive,mul_comm] at he
  have hb := h.potential_bound hx hi ht hj.le hn hcost hd hJ ha (hfoo _ h.data.i.positive he) u
  have hv := h.finite_steps hj hy hK hτ
  exact hb.mono (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv.le) hM))
    (mul_nonneg (Real.sqrt_nonneg _) s.startTime_pos.le)) (norm_nonneg _))
end Critical.Shield.Method.Vary.Gauge.Room
end
