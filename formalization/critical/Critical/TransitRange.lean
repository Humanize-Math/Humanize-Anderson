import Critical.TransitPair

/-! Uniform exactness along any bounded collection of mass
displacements, simultaneously at all the retained dyadic indices. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitRangeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {u : ℝ}

theorem installed_box (hf : MeasuredFamily W φ m u B J A b f) :
    let v := p.installed f A z J
    ∀ᶠ i in Cutoff.approach u, ∀ x ∈ Set.Ioo (v.plan i).I.1 (v.plan i).I.2,
      |x| ≤ v.L * Real.exp (2*i.length) := by
  intro v
  filter_upwards [hf,Cutoff.length_tendsto.eventually (eventually_ge_atTop 1),
    (v.model φ (Seed.copy W 0)).diverges.eventually (eventually_gt_atTop k),
    v.terminal_interval φ b (by change (0:ℝ) < 2; norm_num)] with i ⟨t,he,_⟩ hi hk ht
  intro x hx
  have hw : (v.plan i).I = b.ends i := by
    change (p.plan f A i).I = _
    rw [p.selected f A hi hk t he]
    rfl
  rw [hw] at hx
  exact ht x ⟨hx.1.le,hx.2.le⟩

theorem installed_exact {R : ℝ} (hb : 0 < B) (hR : 0 < R)
    (hm : ∀ v, p.Mounted v u J A f) (hp : (p.installed f A z J).SinglePath u) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
      ∀ a : ℝ, |a| ≤ R → ∀ l, j ≤ l → l ≤ i.last →
        v.ExactAt φ W d B s m l (v.record i ((v.plan i).base+i.width*a) l) := by
  intro v
  filter_upwards [p.installed_uniform f A z hb hm,hp.guard hR] with j hj hh
  filter_upwards [hj,hh] with i hi hr
  intro a ha l hl hu
  exact v.exact_at φ W d B s m i _ l (hi _ l hl hu (hr a ha l hl hu))

end Batch
end Critical.Shield.Method.Vary
