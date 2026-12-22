import Critical.CapSweep
import Critical.CapHold
import Critical.Trajectory

/-! The radial data needed at the initial physical interval and
after a change of schedule. All signs and continuity of the clipped
readout follow from these data. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Set Shooting
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Cap.Sweep

variable {B : ℝ} {D : Set ℝ} {F : ℝ → ℝ} (p : Sweep B F D)
  {x u : ℝ}

theorem bridge (hB : 0 < B) (hx : x ∈ D)
    (hlen : 10 ≤ p.time p.last - p.time p.first)
    (hh : Hold B u (p.a (x,p.first)) (p.q x)) : Bridge B u (F x) := by
  let r := (p.radial x hx p.first p.start.1 (p.start.2 (p.stops x hx))).some
  refine ⟨_,_,_,_,_,hh.reset,r.run,r.cost,?_,p.output x hx⟩
  rcases lt_or_eq_of_le (p.finish.2 (p.stops x hx)) with h | h
  · right
    exact (show 2*B ≤ 4*B by linarith).trans (p.exit_value hx h)
  · left
    rw [h]
    exact (show 20 ≤ 2*(p.time p.last-p.time p.first)+1 by linarith).trans
      (Real.add_one_le_exp _)

end Cap.Sweep

namespace Trajectory.Plan
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} (p : Plan) (b : MassBox φ)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)

/-- At the microscopic radius q is exactly the prescribed variance,
and the measured value is fixed by the given white noise. The next
sweep can be confined to each surviving mass interval. -/
structure History where
  cap : p.B = b.B
  box : p.I = b.ends i
  initial : Cap.Sweep p.B (p.F 0) (points p.I)
  variance : ∀ x ∈ points p.I, initial.q x = i.variance
  entrance : ∀ x ∈ points p.I,
    initial.a (x,initial.first) = i.variance * b.value W i x
  step : ∀ n < p.k, ∀ J, Admissible p.B p.F p.I n J →
    ∃ r : Cap.Sweep p.B (p.F (n+1)) (points J),
      10 ≤ r.time r.last - r.time r.first ∧
        ∀ x ∈ points J, Nonempty (Cap.Hold p.B (p.F n x) (r.a (x,r.first)) (r.q x))

namespace History
variable {p b W i} (h : p.History b W i)

include h in
theorem first_run {x : ℝ} (hx : x ∈ points p.I) : p.FirstRun b W i x := by
  let s := h.initial
  let r := (s.radial x hx s.first s.start.1 (s.start.2 (s.stops x hx))).some
  have he : s.a (x,s.first)/s.q x = b.value W i x := by
    rw [h.entrance x hx,h.variance x hx,mul_div_cancel_left₀ _ i.variance_pos.ne']
  have hb : 0 < p.B := h.cap.symm ▸ b.pos.1
  have hr := r.run
  rw [he] at hr
  exact ⟨_,_,_,_,hr,r.cost.trans (by linarith only [hb]),s.output x hx⟩

include h in
theorem motion : p.Motion b W i := by
  have hb : 0 < p.B := h.cap.symm ▸ b.pos.1
  have ho : p.I.1 ≤ p.I.2 := by rw [h.box]; exact b.ordered i
  refine ⟨h.cap,h.box,h.initial.prefixes hb,h.first_run (left_mem_Icc.mpr ho),
    h.first_run (right_mem_Icc.mpr ho),?_⟩
  intro n hn J hJ
  obtain ⟨r,hl,hr⟩ := h.step n hn J hJ
  exact ⟨r.prefixes hb,fun x hx _ => r.bridge hb hx hl (hr x hx).some⟩

/-- All the surviving original masses reach the final radius.
The actual value, before clipping is small. -/
theorem stay {x : ℝ} (hs : p.Safe x) :
    h.initial.stop x = h.initial.last ∧
    ∀ t ∈ h.initial.I, |h.initial.a (x,t)| < 5*p.B*h.initial.q x := by
  have hb : 0 < p.B := h.cap.symm ▸ b.pos.1
  have hu := hs.2 0 (Nat.zero_le _)
  exact ⟨(h.initial.clipped hs.1 hb hu).1,h.initial.interior hs.1 hb hu⟩

end History
end Trajectory.Plan
end Critical
