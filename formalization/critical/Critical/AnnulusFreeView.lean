import Critical.AnnulusFreeChecks
import Critical.AnnulusFreeSamples
import Critical.AnnulusFreeIdentity

/-! A row-level sufficient condition in the actual mesh, with the
sampling map, heat columns and first and second grid differences
constructed directly from the physical operator. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFreeViewFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match

open TwoLoop.Return.Difference
open scoped ENNReal
local notation "PT" => UnitTorus × UnitTorus

variable {g H : ℝ} {X : TangentV}


local notation "rad" => Tangent.Radii.radius N A θ
local notation "load₀" => d.physicalReadings

structure SamplingBudget (β N θ C : ℝ) : Prop where
  kernel : KernelAffordable β N θ C
  price : FreeSum.Price N θ C
  shifted : FreeSum.Displaces N θ C
  size : (2:ℝ)*annulus N θ ≤ N^(θ/2)

theorem sampling_budget (β : ℝ) (ht : 0 < θ) (hu : θ ≤ 1/400000) (hc : 0 < C) :
    ∀ᶠ N in atTop, SamplingBudget β N θ C := by
  filter_upwards [kernel_affordable β ht hu hc,FreeSum.price ht hc.le,
    FreeSum.displaces ht hc.le,annular_powers ht hc] with N hk hp hd hw
  exact ⟨hk,hp,hd,hw.2.2.2.2.2⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
private theorem mesh_order (hj : j < endIndex) :
    4*annulus N θ ≤ Tangent.Radii.order N A θ j :=
  (d.grids (k:=j+1) hj).cells ⟨j,Nat.lt_succ_self j⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
private theorem mesh_pos (hj : j < endIndex) : NeZero (Tangent.Radii.order N A θ j) :=
  ⟨(lt_of_lt_of_le (Nat.mul_pos (by decide : (0:ℕ)<4)
    (d.grids (k:=j+1) hj).annulus) (d.mesh_order hj)).ne'⟩

def exactView (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β)) :
    FreeSum.View (Tangent.Radii.order N A θ j) N θ := by
  have hl := (d.fit.ratio hj).1
  have hu := (d.fit.ratio hj).2
  have he := hp.place (d.fit.pos hj.le) hl hu
  have hd : N^θ/2 ≤ (Tangent.Radii.order N A θ j:ℝ)*rad (j+1) := by
    rw [mul_comm,← div_inv_eq_mul,inv_order hj]
    exact hl
  have ho : (0:ℝ) < Tangent.Radii.order N A θ j := by
    letI := d.mesh_pos hj
    exact_mod_cast NeZero.pos (Tangent.Radii.order N A θ j)
  have hx : 1/(Tangent.Radii.order N A θ j:ℝ) ≤ rad (j+1) := by
    rw [div_le_iff₀ ho,mul_comm]
    linarith only [hd,hp.separated]
  refine ⟨(d.site (j:=j+1) hj).a,rad (j+1),(d.site hj.le).S,d.fit.pos hj,
    (d.site hj.le).positive,?_,?_,hx,hd⟩
  · rw [d.site_time]
    exact he.1
  · rw [← d.site_time (j:=j+1) hj]
    exact under ((d.radius_upper hj).trans (by linarith only [s.pos]))

def remainingKernel (hj : j < endIndex) (X : TangentV) (z : ℕ → Ω) :=
  (d.current (j:=j) (k:=j+1) hj.le hj) X z - Reading.projected (d.seedEntry hj.le X)

theorem moved_integral (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (X : TangentV) (x : PT) :
    d.moved hj X x = (d.exactView hj hp).paired x (d.remainingKernel hj X) := by
  funext z
  let v := d.exactView hj hp
  let a := d.site (j:=j+1) hj
  let b := d.site (j:=j) hj.le
  have h : 2*b.S ≤ v.w^2 := v.spans
  exact (Reading.carry_test a b h v.small (d.site_time hj)
    (d.site_pair hj) v.positive (d.remainingKernel hj X z) x).trans (by
      change ((a.S:ℂ)⁻¹ * _) = ((v.w^2:ℝ):ℂ)⁻¹ * _
      exact congrArg (fun q : ℝ => (q:ℂ)⁻¹ * FreeSum.Weight.test v.positive
        v.active v.spans v.small v.a (d.remainingKernel hj X z) x)
        (show a.S = v.w^2 from d.site_time (j:=j+1) hj))

def PointSamples (X : TangentV) (j : ℕ) (g H C : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N θ (GreenSum.roomCost β)) (hj : j < endIndex) (x : PT),
    letI := d.mesh_pos hj
    Nonempty (FreeSum.Samples (OffBall.regions W) C ((load₀).D j X) g ((load₀).b j X)
      (reserve N H) (d.mesh_order hj) (d.exactView hj hp) x (d.remainingKernel hj X)
      ((h₀).safe (level s N θ (j+1))))

structure SampledArcs (X : TangentV) (j : ℕ) (g H C : ℝ) : Prop where
  free : d.PointSamples X j g H C
  drift : d.ColumnTest X j H

variable {d}
theorem SampledArcs.point (u : d.SampledArcs X j g H C)
    (hp : SamplingBudget β N θ C) (hg : 0 < g) (hm : 0 ≤ H) : d.PointArcs X j g H := by
  refine ⟨?_,u.drift.green hp.kernel.2 hm⟩
  intro hj x
  letI := d.mesh_pos hj
  rw [d.moved_integral hj hp.kernel.2 X x]
  obtain ⟨s⟩ := u.free hp.kernel.2 hj x
  exact s.estimate hp.price hp.size hp.shifted (hp.kernel.1 (d.mesh_order hj)) hg
    (fun k y => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (d.mesh_order hj) k y)

end Board
end Gauge
end Critical.Shield.Method.Vary
