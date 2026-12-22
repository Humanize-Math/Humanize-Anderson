import Critical.TransitRegistered
import Critical.TransitResolve

/-! Keep the actual prefix of a surviving launch as part of validity.
At the original cutoff no observation has been made. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitRegStepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory.Chart MeanPath

variable {p f A z} {u U : ℝ}

/-- The stronger validity predicate does not change bounded continuation.
The prefix is obtained on the whole band from the shift comparison. -/
theorem Accepted.register (h : p.Accepted f A z u U J)
    (hc : p.Changes f A z u J U) (hu : 0 < U)
    (hd : (p.installed f A z J).DirectSteps φ W d B s m u U) :
    (p.registered f A z J).DirectSteps φ W d B s m u U := by
  let v := p.installed f A z J
  obtain ⟨C,hC,hh⟩ := hd
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hc,hh,Paths.continue_all (by norm_num : (0:ℝ) < 7)
    (show 0 < v.η from z.pos) (show 0 < v.massRate from z.decay) hu.le] with j hj h₁ h₂ hs
  filter_upwards [hj,h₁,h₂] with i hi hshift hstep hready a ha x hx
  obtain ⟨_,hgo⟩ := hstep hready a ha hx
  refine ⟨p.registered_last f A z _ _,?_⟩
  intro l hl hk hprev hv
  obtain ⟨hvalid,hline,hreset⟩ := hgo l hl hk hprev.1 hv
  have init (a : ℝ) (ha : |a| ≤ U) : |v.measuredShift i a i.last| ≤ U := by
    rwa [Chart.measuredShift,if_neg (lt_irrefl _)]
  have he := hs i.last (hl.trans hk.le) (v.measuredShift i) init (hshift hready)
  have ht := hi l hl hk (fun n hn hv => he n (hl.trans hn.le) hv.le) a ha
  exact ⟨⟨hvalid,fun _ => ht.2⟩,hline,hreset⟩

end Batch
end Critical.Shield.Method.Vary
