import Critical.TransitBackward
import Critical.FastModes

/-! The dyadic chart, recorded scalar and aligned mass are fixed
before either comparison. Only numerical rates are selected
after the descent is known. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTestsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable (rates : Contact.Rates)

def TransitTests (u J : ℝ) : Prop :=
  let v := p.installed f A z J
  let align := v.align φ W d B s m
  v.ProfilePath u ∧
  (∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
    let scope := Half.Domain W φ m v.L B J (4*(2*b.B))
    p.LineSteps f A z scope u J R ∧
    v.OffModes φ W d B s m (v.radialChoice d B s) scope align u R σ) ∧
  ∃ C : ℝ, 7 ≤ C ∧ p.ReturnTests f A z rates u J C

variable {p f A z rates} {u : ℝ}

theorem TransitTests.physical (h : p.TransitTests f A z rates u J)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hm : ∀ v, p.Mounted v u J A f)
    (g : Alarm.Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : s.δ ≤ d.s.β)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (norms : Collar.normalized m) (hc : Alarm.OffBall.Clipping W φ 64 B)
    (hc' : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B) :
    let v := p.installed f A z J
    v.PhysicalPathTests φ W u d B J s m (v.align φ W d B s m) rates b := by
  obtain ⟨hp,⟨σ,hσ,hp'⟩,C,hC,hr⟩ := h
  have ha := hp.single
  refine ⟨z.decay,z.pos,z.small,p.installed_last f A z J u,ha,⟨σ,hσ,?_⟩,
    C,by linarith only [hC],hr.backward hb hC hm ha⟩
  intro R hR
  obtain ⟨hs,ht⟩ := hp' R hR
  exact ⟨hs.off hb hR hf hm ha,ht.facets hR ha g hh hb hδ hu hT norms hc hc'⟩

end Batch
end Critical.Shield.Method.Vary
