import PaperAlignment.PrefixSmallPrice
import PaperAlignment.PowerMicroEarliest

/-! Mask history and kernel tails on the initial arcs with a local cap. -/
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

variable {Y : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem prefix_mask_moment {x : State} (h : s.Room (-A,x,0)) {R T : ℝ}
    (hx : Trajectory.Body.Safe β J A x) (hi : Inward (s.sample x) P R T)
    (ht : Through (s.sample x) P Y R) (hj : j < s.grid.k) (hy : s.grid.logPoint (j+1) ≤ Y)
    {n : ℕ} (hn : n ≠ 0) (hcost : Real.exp (-(β/2)*A) ≤ (1/Real.sqrt A)^(2*n))
    (y : UnitTorus) :
    Bound ν₀ (2*n) (fun z => h.maskComplex j z y) (1/Real.sqrt A) := by
  classical
  let i := (s.grid.tiles j).label y
  let E := h.alarmCell j i
  have he : MeasurableSet E := m.readMask_meas W φ h.data.i s.grid B
    h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 j i
  have hp : (ν₀).real E ≤ (1/Real.sqrt A)^(2*n) := by
    refine (measureReal_mono ?_).trans ((prefix_expanded_price h hx hi ht hj hy i).trans hcost)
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
theorem prefix_potential_bound {x : State} (h : s.Room (-A,x,0)) {R T : ℝ}
    (hx : Trajectory.Body.Safe β J A x) (hi : Inward (s.sample x) P R T)
    (ht : Through (s.sample x) P Y R) (hj : j ≤ s.grid.k) (hy : s.grid.logPoint j ≤ Y)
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
    have hm := h.update_bound hj hn (h.prefix_mask_moment hx hi ht hj hy hn hcost) u
    have hu := (ih (Nat.le_of_succ_le hj) ((s.grid.logPoint_mono (Nat.le_succ j)).trans hy)).add hm (by omega)
    simp_rw [h.evolve,ContinuousLinearMap.add_apply]
    apply hu.mono
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

theorem prefix_potential_finite (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ) (hJ : 0 ≤ J)
    {n : ℕ} (hn : n ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {R T : ℝ},
      Trajectory.Body.Safe β J A x → Inward (s.sample x) P R T →
      ∀ {j : ℕ} {t : ℝ}, j < s.grid.k → t ∈ s.grid.arc j → Through (s.sample x) P t R → Real.exp t^2 ≤ M*s.startTime →
      ∀ u : UV, Bound ν₀ (2*n) (fun z => s.potentialAt j (-A,x,0) z u)
        (‖u‖*(C/(Real.sqrt A*s.startTime))) := by
  obtain ⟨D,hD,hfoo⟩ := φ.exists_initialNoiseTest_scale
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt M (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  have hM := q.setup.nonneg
  have hd : 0 ≤ D := by linarith
  refine ⟨barePrice n D J + K*q.setup.M,by unfold barePrice; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),activation_cost q n,
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))] with A ha hcost he
  intro s x h R T hx hi j t hj hy ht hτ u
  have hl : h.data.i.length = A := by rw [data,record_length];simp
  rw [← hl,show Real.exp h.data.i.length = 1/h.data.i.ε from Real.exp_log
    (one_div_pos.mpr h.data.i.positive),lt_div_iff₀ h.data.i.positive,mul_comm] at he
  have hb := h.prefix_potential_bound hx hi ht hj.le hy.1 hn hcost hd hJ ha (hfoo _ h.data.i.positive he) u
  have hv := h.finite_steps hj hy hK hτ
  exact hb.mono (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv.le) hM))
    (mul_nonneg (Real.sqrt_nonneg _) s.startTime_pos.le)) (norm_nonneg _))
open Board Board.Green Tangent.Even.Pieces
variable [HeatRatio]
theorem prefix_earliest (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (D : ℕ) (hJ : 0 ≤ J) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {R T : ℝ},
      Trajectory.Body.Safe β J A x → Inward (s.sample x) P R T →
      ∀ {j : ℕ} {t : ℝ} (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j),
      Through (s.sample x) P t R → Real.exp t^2 ≤ thermalSpan*s.startTime →
      ∀ p : UnitTorus × UnitTorus,
      (ν₀).real {z | A^(-1/8:ℝ)/2 < entrySizeRatio (h.contact hj.le ht) p (Real.exp t) z}
        ≤ Real.exp (-greenRate D A*A)/8 := by
  have hn : initialOrder D ≠ 0 := by unfold initialOrder;omega
  obtain ⟨C,hC,hc⟩ := prefix_potential_finite W φ m B thermalSpan hJ hn
  filter_upwards [hc,initial_tail (μ:=ν₀) D (firstScale q thermalSpan C)]
    with A ha hu s x h R T hx hi j t hj hy ht hτ p
  exact hu (first_kernel h hj hy thermalSpan_pos hτ hC (ha h hx hi hj hy ht hτ) p)
end Critical.Shield.Method.Vary.Gauge.Room
end
