import Critical.AnnulusFrozenBound
import Critical.AnnulusFrozenPhases

/-! Spectral lower bounds hold on the entire extension, including the
endpoint where the actual program may have changed its integer window. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenMovingUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

open RealAxis.HeatSymbol

private theorem frozen_path_gap {A : Hamiltonian} {a : RealAxis.HeatSymbol} {s δ : ℝ}
    (h : Screen.Lower a (Screen.form A) (time s) δ) (hd : β ≤ δ)
    (v : UnitTorusDomain) :
    β*‖(v:UnitTorusL2)‖^2 ≤
      time s * (⟪a.screened s A v,(v:UnitTorusL2)⟫_ℂ).re := by
  have he : Screen.corr a (time s) = a.L s := by
    rw [time,Screen.corr_radius a (Real.exp_pos _),Real.log_exp,neg_neg]
  have hl := h v
  rw [Screen.level,he,Screen.form,Screen.mass] at hl
  rw [screened_apply,inner_add_left,Complex.add_re]
  refine (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans ?_
  rw [← div_le_iff₀' (time_pos s),mul_div_right_comm]
  exact hl


theorem locked_contact (h : Trajectory.Body.Safe β J M x) (hl : N ≤ M)
    (hu : M ≤ (⌊N⌋₊:ℝ)+1) (hj : j ≤ s.grid.k) (he : u ∈ s.grid.arc j) :
    ∃ y : Contact (Space Ω) β, y.a = (s.lockedRolling M x).a ∧
      y.b = (s.lockedRolling M x).pre j ∧ -y.s = u := by
  let p := s.rollingPoint M x
  let d := s.baseAt M x
  let l := Locked.rule W m s.grid (Readout.reference p) ⌊N⌋₊
  let v := s.grid.onArc hj he
  refine ⟨{ s := -u, b := (s.lockedRolling M x).pre j, a := (s.lockedRolling M x).a,
            principal := ?_, pos := q.setup.beta, gap := ?_ },rfl,rfl,neg_neg _⟩
  · exact (congrArg Modes.Kinetic.D (l.principal s.grid s.rolling_good.2.1.1 d j)).trans
      (matrixKinetic_eq_heat (matrixCube_of_upper p.symm p.cube))
  · intro z
    exact frozen_path_gap (s.locked_lower h hl hu hj z _ v.before v.after) s.step

theorem locked_height (h : Trajectory.Body.Safe β J M x) (hl : N ≤ M)
    (hu : M ≤ (⌊N⌋₊:ℝ)+1) (hj : j ≤ s.grid.k) (he : u ∈ s.grid.arc j) :
    heightAt (s.lockedRolling M x) P j u =
      arcMean (s.lockedRolling M x).a ((s.lockedRolling M x).pre j) (law P) u := by
  obtain ⟨y,ha,hb,hs⟩ := s.locked_contact h hl hu hj he
  have hc := div_nonneg q.setup.bound s.startTime_pos.le
  let e := torusOperatorMode 1 (0:Grid 4)
  let C := q.setup.potential/s.startTime
  have hi : Integrable (arcEntry y.a y.b (-y.s)) (supply P) := by
    refine .mono' (integrable_const (‖e‖*((C+C*(y.S/β)*C)*‖e‖))) y.arc_meas.aestronglyMeasurable
      (.of_forall fun z => ?_)
    exact y.arc_bound hc le_rfl z (by rw [hb]; exact s.locked_bound h hl hu hj z)
  rw [ha,hb,hs] at hi
  rw [heightAt,arcMean,Complex.re_ofReal_mul]
  exact congrArg (fun w : ℝ => radiusTime u * w) (integral_re hi)

variable (M : ℝ → ℝ) (f : ℝ → State) (hM : ContinuousOn M D) (hf : ContinuousOn f D)
  (hl : ∀ t ∈ D, N ≤ M t) (hu : ∀ t ∈ D, M t ≤ (⌊N⌋₊:ℝ)+1)
  (hs : ∀ t ∈ D, Trajectory.Body.Safe β J (M t) (f t))

include hM hf hl hu hs in
theorem locked_phases (hd : D.Countable) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂supply P, ContinuousOn
      (fun t => ((s.lockedRolling (M t) (f t)).pre j).V z) D := by
  filter_upwards [s.rolling_seed M f hM hf hl hu hs hd] with z hz
  exact (s.path M f hf hl hs).locked_phases W m s.grid s.rolling_good.2.1.1
    (fun t => s.baseAt (M t) (f t)) z (fun _ _ => rfl) hz
    (fun t ht l h => s.locked_lower (hs t ht) (hl t ht) (hu t ht) h.le z _
      (s.grid.step l h).1 (s.grid.drift l h).2) hj

end Gauge
end Critical.Shield.Method.Vary
