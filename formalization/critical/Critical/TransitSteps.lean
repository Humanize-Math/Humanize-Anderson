import Critical.TransitRange
import Critical.TransitAlign

/-! One-step hypotheses on actual means and physical mass
segments. The start of the induction at the cutoff and the
passage to stored values are automatic. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitStepsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable (scope : Alarm.Course (Space Ω) m → Prop)

def LineSteps (u J R : ℝ) : Prop :=
  let v := p.installed f A z J
  let align := v.align φ W d B s m
  ∃ (C a : ℝ) (L : ℕ), 7 ≤ C ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (v.plan i).Ready →
      ∀ b : ℝ, |b| ≤ R →
        let x := (v.plan i).base+i.width*b
        x ∈ Set.Ioo (v.plan i).I.1 (v.plan i).I.2 →
        ∀ l, j ≤ l → l < i.last →
          v.valid i x (l+1) → |v.measuredShift i b (l+1)| ≤ 2*R+1 →
          p.Cleared z J i x l ∧
          v.LinePair φ W d B s m scope align i x l a L ∧
          RealAxis.Resets φ (Seed.copy W 0) (v.vertex φ (Seed.copy W 0) i x l)
            (v.vertex φ (Seed.copy W 0) i x (l+1)) (scale l) C v.rate

variable {p f A z scope} {u R : ℝ}

theorem LineSteps.off (h : p.LineSteps f A z scope u J R)
    (hb : 0 < B) (hR : 0 < R)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hm : ∀ v, p.Mounted v u J A f) (hp : (p.installed f A z J).SinglePath u) :
    let v := p.installed f A z J
    v.OffSteps φ W d B s m (v.radialChoice d B s) (v.align φ W d B s m) u scope R := by
  intro v
  obtain ⟨C,a,L,hC,hh⟩ := h
  refine ⟨C,a,L,hC,?_⟩
  filter_upwards [hh,p.installed_exact f A z hb hR hm hp,
    scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with j hj ht hN
  filter_upwards [hj,ht,Chart.terminal_corridor,p.installed_box f A z hf] with i hi he hc hbox
  intro hready b' hb' x hx
  refine ⟨p.installed_valid f A z _ _,?_⟩
  intro l hl hv hw hs
  obtain ⟨h₁,h₂,h₃⟩ := hi hready b' hb' hx l hl hv hw hs
  refine ⟨(p.installed_next f A z hv).mpr ⟨h₁,hw⟩,?_,h₃⟩
  have he₀ := he 0 (by rw [abs_zero]; exact hR.le)
  rw [mul_zero,add_zero] at he₀
  exact h₂.off hc (hbox x hx) (fun n hn hn' => he₀ n (hl.trans hn) (hn'.trans hv))
    (fun n hn hn' => he b' hb' n (hl.trans hn) (hn'.trans hv))
    (by linarith only [hC]) (hN.trans (scale_mono hl))

end Batch
end Critical.Shield.Method.Vary
