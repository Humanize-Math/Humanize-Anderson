import Critical.TransitSparseSafe
import Critical.TransitSparseTransfer
import Critical.TransitFilteredCore

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredCarryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}

namespace Prefix

open Shot Shot.Sparse

private theorem heated_fixed {Z : Type} [MeasurableSpace Z] (a : Contact Z β) (c : Contact Z b)
    (hs : a.s = c.s) (ha : a.a = c.a) (hb : a.b = c.b) (z : Z)
    (v : State) (X : UnitTorusOperator) : Shot.sandwich a z v X = Shot.sandwich c z v X := by
  have he : a.T z = c.T z := by rw [Contact.T,Contact.T,hs,ha,hb]
  have hi := a.inverse z
  rw [he] at hi
  have hu : a.G z = c.G z := hi.unique (c.inverse z)
  have hl : lift a z = lift c z := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    rw [lift_eq,lift_eq,hu]
  have hD : insertion a z v = insertion c z v := by
    refine ContinuousLinearMap.ext fun f => ?_
    change kineticJet v (lift a z f) = kineticJet v (lift c z f)
    rw [hl]
  rw [Shot.sandwich,Shot.sandwich,hD,Contact.base,Contact.base,hu,Contact.S,Contact.S,hs]

theorem filtered (h : Prefix s t) (h₁ : s.Room w) (h₂ : t.Room w)
    (hw₁ : ∀ᶠ u in 𝓝 w, s.Room u) (hw₂ : ∀ᶠ u in 𝓝 w, t.Room u)
    {x : ℝ} (p : s.Shot x) (q : t.Shot x) (hx : x < -β*A) (v : Input)
    {U V : ℕ → (ℕ → Ω) → UnitTorusOperator}
    (hU : U (s.grid.firstFace x) =ᵐ[ν₀] V (s.grid.firstFace x)) {D : ℝ}
    (hp : FilteredCost ((ν₀).restrict (h₁.safe (s.grid.firstFace x)))
      (warm_pos (h₁.contact p.bound p.arc).positive)
      (fun z => sandwich (h₁.contact p.bound p.arc) z v.2.1
        (Shot.Sparse.velocity h₁ v U (s.grid.firstFace x) z)) C D) :
    FilteredCost ((ν₀).restrict (h₂.safe (t.grid.firstFace x)))
      (warm_pos (h₂.contact q.bound q.arc).positive)
      (fun z => sandwich (h₂.contact q.bound q.arc) z v.2.1
        (Shot.Sparse.velocity h₂ v V (t.grid.firstFace x) z)) C D := by
  let c := h₁.contact p.bound p.arc
  let e := h₂.contact q.bound q.arc
  have hi := p.early hx
  have hj := (h.shot p hx).2
  have hb : c.b = e.b := by
    apply congrArg (restrictSample (restore_measurable W))
    exact (h.stages h₁ h₂ hi).trans (congrArg h₂.stage hj)
  have hh : (fun z => (Shot.sandwich c z v.2.1 (Shot.Sparse.velocity h₁ v U (s.grid.firstFace x) z)))
      =ᵐ[(ν₀).restrict (h₁.safe (s.grid.firstFace x))]
      (fun z => (Shot.sandwich e z v.2.1 (Shot.Sparse.velocity h₂ v V (t.grid.firstFace x) z))) := by
    filter_upwards [h.jet h₁ h₂ hi hw₁ hw₂ v,ae_restrict_of_ae hU] with z hz hz'
    rw [heated_fixed c e rfl rfl hb,← hj,Shot.Sparse.velocity,Shot.Sparse.velocity,hz,hz']
  rw [show h₂.safe (t.grid.firstFace x) = h₁.safe (s.grid.firstFace x) by
    rw [← hj,h.safe h₁ h₂ hi]]
  exact hp.congr hh

end Prefix

end Gauge
end Critical.Shield.Method.Vary
