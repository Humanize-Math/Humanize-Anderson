import PaperAlignment.PowerMicroEarliest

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
open scoped ContinuousMap
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem peak_mask {x : State} (h : s.Room (-A,x,0)) {R T : ℝ}
    (hx : Trajectory.Body.Safe β J A x) (hi : Inward (s.sample x) P R T)
    (ht : Through (s.sample x) P (-β*A) R) (hj : j < s.grid.k)
    {n : ℕ} (hn : n ≠ 0) {η : ℝ} (hη : 0 < η) (hcost : Real.exp (-(β/2)*A) ≤ η^(2*n))
    (y : UnitTorus) :
    Bound ν₀ (2*n) (fun z => h.maskComplex j z y) η := by
  classical
  let i := (s.grid.tiles j).label y
  let E := h.alarmCell j i
  have he : MeasurableSet E := m.readMask_meas W φ h.data.i s.grid B
    h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 j i
  have hp : (ν₀).real E ≤ η^(2*n) := by
    refine (measureReal_mono ?_).trans ((expanded_price h hx hi ht hj i).trans hcost)
    intro z hz
    refine ⟨z,hz,?_⟩
    rw [sub_self,norm_zero,mul_zero]
    exact gateWidth_pos m
  have hm := (show Continuous (fun u : C(UnitTorus,ℂ) => u y) from continuous_id.eval continuous_const).comp_stronglyMeasurable (h.maskComplex_meas j)
  have he' : Bound ν₀ (2*n) (E.indicator (fun _ => (1:ℝ))) η := by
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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem peak_update (h : s.Room w) (hj : j < s.grid.k)
    {n : ℕ} (hn : n ≠ 0)
    {η : ℝ} (hη : 0 < η) (hh : ∀ y, Bound ν₀ (2*n) (fun z => h.maskComplex j z y) η)
    (u : UV) :
    Bound ν₀ (2*n) (fun z => s.update j (h.mask j z) u)
      (‖u‖*(q.setup.M*η/s.startTime)) := by
  let τ := s.grid.t (j+1)
  have ht := s.grid.pos (j+1)
  let T := Screen.CutHeat.operator
    (div_pos ht (sq_pos_of_pos s.rolling_good.2.1.1))
    (Seed.χ_measurable τ) (Seed.χ_range τ)
  have hM := q.setup.nonneg
  have hf : ‖T‖ ≤ 1 :=
    (Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos s.rolling_good.2.1.1))
      (by positivity : 0 < Real.sqrt τ/20) (χ_measurable _) (χ_range _) (χ_inner ht)).contract
  have hs : s.startTime ≤ τ := s.grid.first _ hj
  have hh' := multiplicationBound hn (by positivity : 0 ≤ η)
    (h.maskComplex_meas j) hh (T u)
  have hm : Continuous (fun G => s.update j G u) :=
    (s.update j).continuous.clm_apply continuous_const
  refine (hh'.weighted (div_nonneg hM ht.le)
    ((hm.comp_stronglyMeasurable (h.mask_meas j)).aestronglyMeasurable)
    (.of_forall fun z => update_piece T hf (h.maskComplex j z) hM ht u)).mono ?_
  have hu := (T.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
  refine (mul_le_mul (div_le_div_of_nonneg_left hM s.startTime_pos hs)
    (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity) (div_nonneg hM s.startTime_pos.le)).trans_eq ?_
  ring

theorem peak_potential {x : State} (h : s.Room (-A,x,0)) {R T : ℝ}
    (hx : Trajectory.Body.Safe β J A x) (hi : Inward (s.sample x) P R T)
    (ht : Through (s.sample x) P (-β*A) R) (hj : j ≤ s.grid.k)
    {n : ℕ} (hn : n ≠ 0) {η : ℝ} (hη : 0 < η) (hcost : Real.exp (-(β/2)*A) ≤ η^(2*n))
    {D : ℝ} (hD : 0 ≤ D) (hJ : 0 ≤ J) (ha : 1 ≤ A)
    (hd : ∀ y, ‖initialNoiseTest φ h.data.i.positive y‖ ≤ D/h.data.i.ε^2)
    (u : UV) :
    Bound ν₀ (2*n) (fun z => s.potentialAt j (-A,x,0) z u)
      (‖u‖*((barePrice n D J + j*q.setup.M*η*Real.sqrt A)/(Real.sqrt A*s.startTime))) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_mul,zero_mul,add_zero]
    exact h.bare_bound hx hn hD hJ ha hd u
  | succ j ih =>
    have hm := h.peak_update hj hn hη (h.peak_mask hx hi ht hj hn hη hcost) u
    have hu := (ih (Nat.le_of_succ_le hj)).add hm (by omega)
    simp_rw [h.evolve,ContinuousLinearMap.add_apply]
    apply hu.mono
    rw [Nat.cast_succ]
    have ha' := s.pos
    have ht' := s.startTime_pos
    exact le_of_eq (by field_simp; ring)

end Critical.Shield.Method.Vary.Gauge.Room
end
