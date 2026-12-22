import Critical.AnnulusPhysical
import Critical.AnnulusStill

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularTerminalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot y) (h : g.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (g.grid.firstFace y)

open Tangent


open Lens.Annular
open LinearFlow.Meter

variable {f : Fourier → ℝ} {Z σ : ℝ}

def stillSensor (hs : 0 < σ) (hf : RealAxis.Controlled Z f) :
    Sensor (c₀).b.V (p.stillObserved σ f w) (p.stillGradient h σ f) where
  read V := Lens.pinnedTest (-y) σ f (Lens.principal (c₀).b.ref,(c₀).P,V)
  actual z := (p.pinned_eq hs h z).symm
  smooth z := by
    let l := fun V : Operator => (Lens.principal (c₀).b.ref,(c₀).P,V)
    have hl : ContDiffAt ℝ 1 l ((c₀).b.V z) :=
      contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
    have he : ContDiffAt ℝ 1 (Lens.pinnedTest (-y) σ f) (l ((c₀).b.V z)) :=
      Lens.pinned_smooth (c₀) z h.near q.short hs hf
    exact he.comp ((c₀).b.V z) hl
  derivative z := by
    let l := fun V : Operator => (Lens.principal (c₀).b.ref,(c₀).P,V)
    let L := (0 : Operator →L[ℝ] Operator).prod
      ((0 : Operator →L[ℝ] Operator).prod (ContinuousLinearMap.id ℝ Operator))
    have hl : HasFDerivAt l L ((c₀).b.V z) :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    have he : ContDiffAt ℝ 1 (Lens.pinnedTest (-y) σ f) (l ((c₀).b.V z)) :=
      Lens.pinned_smooth (c₀) z h.near q.short hs hf
    exact (he.differentiableAt le_rfl).hasFDerivAt.comp ((c₀).b.V z) hl
  bound := by
    refine ⟨1,fun z => ?_⟩
    rw [p.still_eq σ f h,Real.norm_eq_abs]
    exact hf.bound _
  lip := by
    refine ⟨⟨stillRate β σ,by unfold stillRate; positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
    rintro _ ⟨z,rfl⟩ _ ⟨u,rfl⟩
    exact test_lip (c₀) h.near q.short hs hf z u

theorem still_gradient_bound (hs : 0 < σ) (hf : RealAxis.Controlled Z f) (z : ℕ → Ω) :
    ‖p.stillGradient h σ f z‖ ≤ stillRate β σ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold stillRate; positivity) ?_
  intro T
  exact test_cost (c₀) h.near q.short hs hf z T

theorem measured_fixed {d : MotionData g U} (a : d.Annuli)
    (e : a.Evolves (c₀).b.V M)
    (hs : 0 < σ) (hf : RealAxis.Controlled Z f)
    (hK : stillRate β σ*M ≤ a.K) :
    d.Read (p.stillObserved σ f w) (p.stillGradient h σ f) :=
  a.observe (p.stillSensor h hs hf) e (p.still_gradient_bound h hs hf) hK

end Shot
end Gauge
end Critical.Shield.Method.Vary
