import Critical.FastMargin
import Critical.MeterBasis
import Critical.AlarmBridgeCoupling

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastGaugeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


variable {a : Coordinates.Kinetic}

theorem room_end (hx : Inside N x) (h : ‖kinetic x‖ ≤ β/1024) : s.Room (-N,x,0) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [neg_neg]
  · linarith only [s.large]
  · linarith
  · exact hx
  · exact h.trans (by linarith only [q.beta])
  have hm := s.pos
  have hu := Nat.lt_floor_add_one N
  have hb := (s.start 0).hb
  have hc : |x.1-1| ≤ (2+1)*Real.exp (2*N) := by
    have h := abs_sub x.1 1
    rw [abs_one] at h
    linarith only [hx.mass,h,Real.add_one_le_exp (2*N),hm]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hc (B*Real.exp (2*N))) s.startTime_pos.le).trans ?_
  rw [← add_mul,startTime,micro,record_length]
  have h₀ : Real.exp (-2*((⌊N⌋₊:ℝ)+1)) * Real.exp (2*N) ≤ 1 := by
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith only [hu]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (2+1+B)*8)]

/-- The measured physical sample at the last grid time. Its random
coordinates are the same restored coordinates used in the mean tests. -/
def finalPhase (x : State) : Sample (ℕ → Ω) :=
  restrictSample (restore_measurable W) ((s.sample x).pre s.grid.k)

def acquisition : ℝ := s.grid.t s.grid.k

variable {s} in
theorem Room.finalPhase_eq (h : s.Room (-N,x,0)) :
    s.finalPhase x = restrictSample (restore_measurable W) (h.stage s.grid.k) := by
  have h₁ : (s.fixedCourse s.pos x).pre s.grid.k = (s.sample x).pre s.grid.k := by
    rw [s.fixed_rolling le_rfl]
    exact (s.rolling_sync s x le_rfl rfl).phase _ (fun l _ =>
      congrFun (s.mesh_eq x).2.symm l)
  have he {M : ℝ} (hm : 0 < M) (he : M = N) :
      s.fixedCourse hm x = s.fixedCourse s.pos x := by subst M; rfl
  change s.finalPhase x = restrictSample _ ((s.fixedCourse h.pos x).pre s.grid.k)
  rw [he h.pos (neg_neg N),h₁]
  rfl

variable {s} in
theorem Room.point_eq (h : s.Room (-N,x,0)) :
    h.data.c = x.1 ∧ h.data.g = x.2.1 ∧ h.data.G = G x :=
  values h.pos x h.inside

theorem gap_end (hx : Inside N x) (h : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/1024) :
    LinearFlow.Meter.Safe (s.finalPhase x) s.acquisition a (s.acquisition/(β/2)) := by
  let r := s.room_end hx h
  have hn : matrixCube r.data.G (β/1024) := by rw [r.point_eq.2.2]; exact cube x h
  have hb : β ≤ 1 := by linarith only [q.short]
  rw [r.finalPhase_eq]
  refine LinearFlow.Meter.safe_of_lower (s.grid.pos _) q.beta hb s.step r.cube hn ha ?_
  intro z
  exact r.lower le_rfl (restore W z) _ le_rfl
    (le_mul_of_one_le_left (s.grid.pos _).le (by linarith only [q.setup.pos]))

end Gauge
end Critical.Shield.Method.Vary

