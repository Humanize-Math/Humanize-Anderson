import Critical.TransitTicks
import Critical.TransitReach

/-! The record at the cut inside the first strip represents the
actual state once the screen is set above the accumulated error.
The clock is controlled at the accuracy needed for mass alignment. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTunedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem top_represents (hi : 1 ≤ i.length) (hk : k < i.last)
    (hu : Trajectory.Body.Safe d.s.β J (scale i.last) (p.vertexState i x i.last))
    (hm : ‖kinetic (p.vertexState i x i.last)‖ ≤ z.D/scale i.last) :
    let v := p.installed f A z J
    v.point i.last (v.record i x i.last) =
      Trajectory.Body.record (scale_pos i.last) (p.vertexState i x i.last) := by
  intro v
  have he := p.installed_agree f A z (J := J) (x := x) hi hk.le le_rfl
    (fun h => (lt_irrefl _ h).elim)
  rw [p.snapshot_eq hu (fun _ => hm)] at he
  exact (state_record _ _).symm.trans (congrArg (Trajectory.Body.record (scale_pos i.last)) he)

theorem split_tuned {H : ℝ} (hb : d.s.β ≤ 1) (hz : 8*r.accumulated ≤ z.D) (u : ℝ) :
    ∀ᶠ i in Cutoff.approach u, ∀ x : ℝ,
      |couplingClock i.y-i.length| ≤ H →
      Balanced (couplingClock i.y-i.length) r.accumulated r.δ (i.stopLength 1)
        (scale i.last) (p.vertexState i x i.last) →
      Trajectory.Body.Safe d.s.β J (scale i.last) (p.vertexState i x i.last) →
        ‖kinetic (p.vertexState i x i.last)‖ ≤ z.D/scale i.last ∧ p.TopClock f A z J i x := by
  let v := p.installed f A z J
  have hh : Tendsto Cutoff.last (Cutoff.approach u) atTop :=
    (v.model φ (Seed.copy W 0)).diverges
  filter_upwards [hh.eventually (eventually_gt_atTop k),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    (scale_tendsto.comp hh).eventually (eventually_ge_atTop (4:ℝ)),
    (scale_tendsto.comp hh).eventually (Seed.sqrt_clock (clockCost r.accumulated r.δ + H))]
    with i hk hi hn he
  intro x hξ h hsafe
  change 4 ≤ scale i.last at hn
  have hl : scale i.last ≤ 2*i.stopLength 1 := by
    rw [Cutoff.stopLength]
    linarith only [hi]
  have hw : 1 ≤ i.stopLength 1 := by linarith only [hl,hn]
  have h₀ : 0 < i.stopLength 1 := zero_lt_one.trans_le hw
  have hm : ‖kinetic (p.vertexState i x i.last)‖ ≤ z.D/scale i.last := by
    refine h.matrix.trans ((div_le_div_iff₀ h₀ (scale_pos _)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right hz h₀.le,
      mul_le_mul_of_nonneg_left hl r.positive.le]
  refine ⟨hm,?_⟩
  have hu := h.tuned.trans (mul_le_of_le_one_right (clockCost_pos r.positive r.power).le
    (Real.rpow_le_one_of_one_le_of_nonpos hw (neg_nonpos.mpr r.power.le)))
  have ht := abs_sub_le (deviation (scale i.last) (p.vertexState i x i.last))
    (couplingClock i.y-i.length) 0
  rw [sub_zero,sub_zero] at ht
  have hc := he _ (hsafe.clock_lower hb hn) (ht.trans (add_le_add hu hξ))
  unfold TopClock
  dsimp only
  rw [p.top_represents f A z hi hk hsafe hm,clock_eq _ _ hsafe.toInside,
    (values _ _ hsafe.toInside).2.2]
  exact hc

end Batch
end Critical.Shield.Method.Vary
