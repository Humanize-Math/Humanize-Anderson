import Critical.TransitGateMassGap
import Critical.TransitGateCentralRead

/-! The two readings use one physical cutoff. This comparison is
independent of how either point was reached on the lower interval. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitGatePairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)


open Alarm Trajectory.FirstContact
variable {J A R : ℝ} {e : TailRange} {rates : Contact.Rates}




def PairAdjustment (J A : ℝ) (j : ℕ) (p z : Record.Box) : Prop :=
  let k := j+1
  let w := q.point k p
  let y := q.point k z
  let F (l : ℕ) := q.physicalMean φ W d B s m (q.radialChoice d B s) l
  ∃ a : ℝ, |a| ≤ q.L*Real.exp (2*scale k) ∧
    (q.Same k p z → a = w.c) ∧
    F k y.i y.G a = q.localMean φ W d B s m k p ∧
    q.SafeMasses φ W d B s m J A y k (uIoo a y.c) ∧
    q.SafeMasses φ W d B s m J A y j (uIoo a y.c) ∧
    |F j w.i w.G w.c - F j y.i y.G a| ≤ Real.exp (-(8*(2*q.massRate))*scale j)/2

variable {q φ W d B s m} {k j : ℕ}

theorem PairAdjustment.shifted {i : Cutoff} {x : ℝ}
    (h : q.PairAdjustment φ W d B s m J A j
      (q.record i (q.plan i).base (j+1)) (q.record i x (j+1)))
    (hb : let p := q.record i (q.plan i).base
      let w := q.point (j+1) (p (j+1))
      |q.localMean φ W d B s m j (p j) -
       q.physicalMean φ W d B s m (q.radialChoice d B s) j w.i w.G w.c| ≤
          Real.exp (-(8*(2*q.massRate))*scale j)/4) :
    q.ShiftedMass φ W d B s m J A i x j := by
  obtain ⟨a,ha,hs,he,h₁,h₂,hgap⟩ := h
  refine ⟨a,ha,hs,he,h₁,h₂,?_⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add hb hgap).trans
    (by linarith only [Real.exp_pos (-(8*(2*q.massRate))*scale j)]))

end Critical.Trajectory.Chart

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateSinglePairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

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




variable {rates : Contact.Rates} {u : ℝ}


variable {e : TailRange}

variable {H ρ : ℝ} {t : Launch W i b}
open Critical.Shooting


def Adjustments (J u : ℝ) : Prop :=
  let v := p.installed f A z J
  let R := (3/2)*b.B
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (v.plan i).Ready → ∀ x l, j ≤ l → l < i.last →
      v.valid i x (l+1) → v.Guard i x (l+1) → p.Present f A i x l →
      let w := v.record i (v.plan i).base (l+1)
      let y := v.record i x (l+1)
      v.ShortClock (v.point (l+1) w) → v.Started φ W d B s m R (v.point (l+1) w) l →
      v.ShortClock (v.point (l+1) y) → v.Started φ W d B s m R (v.point (l+1) y) l →
      v.PairAdjustment φ W d B s m J (4*(2*b.B)) l w y

variable {p f A z}

theorem Adjustments.shifted (h : p.Adjustments f A z J u)
    (hc : p.CentralRead f A z J (8*(2*z.σ)) u) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
      (v.plan i).Ready → ∀ x l, j ≤ l → l < i.last →
        v.valid i x (l+1) → v.Guard i x (l+1) → p.Present f A i x l →
        let y := v.point (l+1) (v.record i x (l+1))
        v.ShortClock y → v.Started φ W d B s m ((3/2)*b.B) y l →
          v.ShiftedMass φ W d B s m J (4*(2*b.B)) i x l := by
  intro v
  filter_upwards [h,hc] with j h₁ h₂
  filter_upwards [h₁,h₂] with i h hbase
  intro hr x l hj hl hv hg hp y hclock hstart
  obtain ⟨h₁,h₂,h₃⟩ := hbase l hj hl
  exact (h hr x l hj hl hv hg hp h₁ h₂ hclock hstart).shifted h₃

end Batch
end Critical.Shield.Method.Vary
