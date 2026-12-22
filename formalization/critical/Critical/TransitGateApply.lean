import Critical.TransitGateBounds

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateApplyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open MeanPath


variable {p f A} {u U : ℝ} {e : TailRange} {rates : Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]

private theorem join_first {x y a b : ℝ} (h₁ : |x-a| ≤ 1/4) (h₂ : |y-b| ≤ 1/4)
    (h₃ : |b-a| ≤ 1/2) : |x-y| ≤ 1 := by
  rw [abs_sub_comm] at h₂ h₃
  exact (abs_sub_le x a y).trans
    ((add_le_add h₁ ((abs_sub_le a b y).trans (add_le_add h₃ h₂))).trans (by norm_num))

include z in
theorem GateTests.comparison (h : p.GateTests f A u U J)
    (hU : 0 < U)
    (hb : 0 < B) (norms : Collar.normalized m)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hj : b.M ≤ J)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i)) :
    p.FirstComparison f A u U J := by
  filter_upwards [h,p.first_readings f A z hU hb norms hs data
    (by linarith only [b.pos.1]) hj history] with i ⟨hn,r₁,_,hb,_,hlink⟩ hread
  intro hi hk g c hinspect a ha
  have ht := hlink hi hk hinspect
  have h₀ := ht 0 (by rw [abs_zero]; exact hU.le)
  dsimp only at h₀
  rw [mul_zero,add_zero] at h₀
  exact join_first (ht a ha) h₀ (hread hn r₁ hb a ha)

end Batch
end Critical.Shield.Method.Vary

