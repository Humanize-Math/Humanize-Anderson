import Critical.ClockDiagonalFrame

/-! Exact response to a physical displacement and to the simultaneous change of reference. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalStepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y


variable {v : Input} {θ : ℝ} (k : Grid 4) (z : ℕ → Ω)

def fieldStep {g : Gauge W φ m B A} (j : ℕ) (u v : Input) (θ : ℝ) (z : ℕ → Ω) (f : UnitTorusDomain) :=
  kineticJet v.2.1 f + (θ⁻¹ • (g.potentialAt j (u + θ • v) z - g.potentialAt j u z))
    (f:UnitTorusL2)

def screenStep (y : ℝ) (u v : Input) (θ : ℝ) (f : UnitTorusDomain) :=
  slope (fun r : ℝ => screen (radiusTime y) (kinetic u.2.1 + r • kinetic v.2.1)) 0 θ
    (f:UnitTorusL2)

theorem screen_expand (ht : θ ≠ 0) (f : UnitTorusDomain) :
    (θ:ℂ) • screenStep y w v θ f =
      screen t₀ (kinetic w.2.1+θ • kinetic v.2.1) (f:UnitTorusL2) -
      screen t₀ (kinetic w.2.1) (f:UnitTorusL2) := by
  rw [screenStep,slope_def_module,sub_zero,zero_smul,add_zero,
    ContinuousLinearMap.smul_apply,Complex.coe_smul,smul_inv_smul₀ ht,
    ContinuousLinearMap.sub_apply]

theorem field_expand (hh : g.Room (w + θ • v)) (ht : θ ≠ 0) (f : UnitTorusDomain) :
    (θ:ℂ) • fieldStep (g:=g) (g.grid.firstFace y) w v θ z f =
      (hh.contact p.bound p.arc).b.A z f - (c₀).b.A z f := by
  let j := g.grid.firstFace y
  change _ = ((hh.stage j).ref.D f + (hh.stage j).V (restore W z) (f:UnitTorusL2)) -
    ((h.stage j).ref.D f + (h.stage j).V (restore W z) (f:UnitTorusL2))
  rw [add_sub_add_comm,fieldStep,kineticJet_eq h hh,smul_add,
    ContinuousLinearMap.smul_apply,Complex.coe_smul,Complex.coe_smul,smul_inv_smul₀ ht,
    ContinuousLinearMap.sub_apply,hh.potential,h.potential]

theorem full_step (hh : g.Room (w+θ • v)) (ht : θ ≠ 0) :
    let f := p.modeState h k z
    let x := kinetic w.2.1+θ • kinetic v.2.1
    reaction (hh.contact p.bound p.arc).b t₀ x z
      (e k+(θ:ℂ) • (fieldStep (g:=g) (g.grid.firstFace y) w v θ z f +
        screenStep y w v θ f)) = (f:UnitTorusL2) := by
  intro f x
  let d := hh.contact p.bound p.arc
  have he : e k = (c₀).b.A z f + screen t₀ (kinetic w.2.1) (f:UnitTorusL2) :=
    (p.mode_solve h k z).symm
  have hg : Secure d.b t₀ x (t₀/β) := (p.mode_frame hh).1
  rw [smul_add,p.field_expand h z hh ht,screen_expand ht,he]
  have hid : (c₀).b.A z f + screen t₀ (kinetic w.2.1) (f:UnitTorusL2) +
      (d.b.A z f - (c₀).b.A z f +
      (screen t₀ x (f:UnitTorusL2) - screen t₀ (kinetic w.2.1) (f:UnitTorusL2))) =
      d.b.A z f + screen t₀ x (f:UnitTorusL2) := by abel
  rw [hid]
  exact (hg.solve z).1.inverse_apply f

theorem frozen_step (ht : θ ≠ 0)
    (hg : Secure (c₀).b t₀ (kinetic w.2.1+θ • kinetic v.2.1) (2*(t₀/β))) :
    let f := p.modeState h k z
    reaction (c₀).b t₀ (kinetic w.2.1+θ • kinetic v.2.1) z
      (e k+(θ:ℂ) • screenStep y w v θ f) = (f:UnitTorusL2) := by
  intro f
  have he : e k = (c₀).b.A z f + screen t₀ (kinetic w.2.1) (f:UnitTorusL2) :=
    (p.mode_solve h k z).symm
  rw [screen_expand ht,he,add_assoc,add_sub_cancel]
  exact (hg.solve z).1.inverse_apply f

end Shot
end Gauge
end Critical.Shield.Method.Vary
