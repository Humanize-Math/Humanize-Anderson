import Critical.TransitChange
import Critical.TransitLater

/-! The two physical endpoint estimates and the resolvent resets
are only needed on the portion reached by the shooting experiment. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEdgesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000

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


variable {u U R T : ℝ} {e : TailRange} {rates : Contact.Rates}

def Edges (u J R U : ℝ) : Prop :=
  let v := p.installed f A z J
  ∃ C : ℝ, 7 ≤ C ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (v.plan i).Ready →
      ∀ l, j ≤ l → l < i.last →
        (∀ n, l < n → n < i.last → ∀ a : ℝ, |a| ≤ U → |v.measuredShift i a n| ≤ 2*U+1) →
        (∀ n, l ≤ n → n < i.last → ∀ a : ℝ, |a| ≤ U →
          p.Cleared z J i ((v.plan i).base+i.width*a) n) →
        ∀ a : ℝ, |a| ≤ U →
          let x := (v.plan i).base+i.width*a
          v.Side φ W d B s m R i x l ∧
          RealAxis.Resets φ (Seed.copy W 0) (v.vertex φ (Seed.copy W 0) i x l)
            (v.vertex φ (Seed.copy W 0) i x (l+1)) (scale l) C v.rate

def Changes (u J U : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (v.plan i).Ready →
    ∀ l, j ≤ l → l < i.last →
      (∀ n, l < n → n < i.last → ∀ a : ℝ, |a| ≤ U → |v.measuredShift i a n| ≤ 2*U+1) →
      ∀ a : ℝ, |a| ≤ U →
      |v.measuredShift i a l-v.measuredShift i a (l+1)| ≤
        7*scale l^(-v.η)*|v.measuredShift i a (l+1)|+7*Real.exp (-v.massRate*scale l)

variable {p f A z}

theorem Edges.steps (h : p.Edges f A z u J R U) (hU : 0 < U)
    (hlate : p.Later f A z u U J) (htop : p.SoundTop f A z J u)
    (hchange : p.Changes f A z u J U) :
    p.SideSteps f A z u J R U := by
  let v := p.installed f A z J
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,hlate,hchange,Paths.continue_all (by norm_num : (0:ℝ) < 7)
    (show 0 < v.η from z.pos) (show 0 < v.massRate from z.decay) hU.le] with j hj hv hc hs
  filter_upwards [hj,hv,hc,htop U] with i hi hclear hshift ht
  intro hready a ha x _ l hl hk _ _
  have init (a : ℝ) (ha : |a| ≤ U) : |v.measuredShift i a i.last| ≤ U := by
    rwa [Chart.measuredShift,if_neg (lt_irrefl _)]
  have hu := hs i.last (hl.trans hk.le) (v.measuredShift i) init (hshift hready)
  have he (n) (hn : l ≤ n) (hv : n < i.last) :=
    hclear n (hl.trans hn) hv (fun t hnt hti => hu t ((hl.trans hn).trans hnt.le) hti.le)
  exact ⟨he l le_rfl hk a ha,fun _ => (ht a ha).2.2,hi hready l hl hk
    (fun n hn hv => hu n (hl.trans hn.le) hv.le) he a ha⟩


end Batch
end Critical.Shield.Method.Vary
