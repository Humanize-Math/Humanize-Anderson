import PaperAlignment.PowerPeakBoth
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
open Classical Metric



local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem double_meas (h : s.Room w) (j : ℕ) (hj : j < s.grid.k)
    (i : Fin (s.grid.tiles j).n) :
    MeasurableSet (h.doubleAlerts D d j i) := by
  let p := (s.grid.tiles j).center i
  let r := Real.sqrt (s.grid.t (j+1))
  let V := {f : C(UnitTorus,ℝ) | ∃ u : UnitTorus, dist u p ≤ D*r ∧ f u ≠ 0}
  have hv : IsOpen V := by
    have hh : V = ⋃ u ∈ {u : UnitTorus | dist u p ≤ D*r},
        {f : C(UnitTorus,ℝ) | f u ≠ 0} := by
      ext f
      simp only [V,Set.mem_setOf_eq,mem_iUnion,exists_prop]
    rw [hh]
    exact isOpen_iUnion fun u => isOpen_iUnion fun _ =>
      isOpen_ne_fun (continuous_eval_const u) continuous_const
  rw [doubleAlerts,rightAlerts,dif_pos hj,heatAlerts,dif_pos hj]
  refine MeasurableSet.union (MeasurableSet.union (MeasurableSet.union
    (hot_measurable _ _ _ _ _) ?_) (hot_measurable _ _ _ _ _)) ?_
  · exact m.readMask_meas W φ h.data.i s.grid B h.data.c h.data.kinetic
      h.symbol s.rolling_good.2.1.1 j i
  exact (h.mask_meas j).measurable hv.measurableSet

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem double_left (h : s.Room w) (hD : 0 < D) (hd : 0 < d) (hj : j < s.grid.k)
    (i : Fin (s.grid.tiles j).n) (hM : 0 < M) (hsub :
      let p := (s.grid.tiles j).center i
      let r := Real.sqrt (s.grid.t (j+1))
      h.rightAlerts D d j i ⊆ h.nearTrigger j p M r ∪ h.heatAlerts D (d/2) j i) :
    let p := (s.grid.tiles j).center i
    let r := Real.sqrt (s.grid.t (j+1))
    h.doubleAlerts D d j i ⊆ h.nearTrigger j p (M+D+1) r ∪ h.heatAlerts D (d/2) j i := by
  intro p r z hz
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have he {L : ℝ} (hl : L ≤ M+D+1) (hz : z ∈ h.nearTrigger j p L r) :
      z ∈ h.nearTrigger j p (M+D+1) r := by
    obtain ⟨u,hu,hh⟩ := hz
    exact ⟨u,hu.trans (mul_le_mul_of_nonneg_right hl hr.le),hh⟩
  rcases hz with ((hz|hz)|hz)|hz
  · right
    rw [heatAlerts,dif_pos hj] at hz ⊢
    obtain ⟨u,hu,hv,hh⟩ := hz
    exact ⟨u,hu,hv,(half_lt_self hd).trans hh⟩
  · rw [h.alarmCell_eq] at hz
    obtain ⟨u,hu,hh⟩ := hz
    have hx : (s.grid.tiles j).label u = i := hu
    exact .inl (he (L:=1) (by linarith) ⟨u,by unfold p; rw [one_mul,←hx]; exact (s.grid.tiles j).near u,hh⟩)
  · exact Or.imp (he (by linarith : M ≤ M+D+1)) id (hsub hz)
  exact .inl (he (by linarith) hz)
end Critical.Shield.Method.Vary.Gauge.Room
end
