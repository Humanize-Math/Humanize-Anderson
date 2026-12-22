import Critical.TransitOriginal
import Critical.TransitTests

/-! Only the last dyadic clock is separate from the path clock.
The matrix bound at that index follows from the construction. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTicksInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def TopClock (J : ℝ) (i : Cutoff) (x : ℝ) : Prop :=
  let v := p.installed f A z J
  let l := i.last
  let r := v.point l (v.record i x l)
  |r.i.y*Real.sqrt r.G.det/scale l-1| ≤ 1/Real.sqrt (scale l)

theorem installed_clock {u U : ℝ} (hU : 0 < U)
    (hp : (p.installed f A z J).SinglePath u) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ a : ℝ, |a| ≤ U →
      let x := (v.plan i).base+i.width*a
      ∀ l, j ≤ l → l ≤ i.last → (l = i.last → p.TopClock f A z J i x) →
        v.ShortClock (v.point l (v.record i x l)) := by
  intro v
  filter_upwards [Chart.Guard.sqrt_range v u,hp.guard hU,
    scale_tendsto.eventually (eventually_ge_atTop (z.D^2))] with j hj hv hh
  filter_upwards [hj,hv] with i hi hg
  intro a ha x l hl hk ht
  rcases hk.eq_or_lt with he|he
  · subst l
    refine ⟨?_,ht rfl⟩
    have hu := (p.installed_top f A z J i x).1
    have hn := scale_pos i.last
    have hb : z.D/scale i.last ≤ 1/Real.sqrt (scale i.last) := by
      rw [div_le_div_iff₀ hn (Real.sqrt_pos.mpr hn),one_mul]
      exact (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (hh.trans (scale_mono hl)))
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hn.le)
    exact fun r t => (hu r t).trans hb
  obtain ⟨_,h₁,h₂⟩ := hi x l hl he (hg a ha l hl hk)
  rw [(v.point l (v.record i x l)).size.length] at h₁ h₂
  exact ⟨h₂,h₁⟩

end Batch
end Critical.Shield.Method.Vary
