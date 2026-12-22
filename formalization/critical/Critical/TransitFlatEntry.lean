import Critical.TransitFlatActive
import Critical.TransitFlatTape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fixedEntryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℝ}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent Tangent.Match
open Lifts (MatrixData)
variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {Γ I : Type} [MeasurableSpace Γ] {h : s.Room w} {U Y : ℝ} {e : State}
local notation "Column" => Tangent.Match.Velocity MatrixData


open Tangent.Radii

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Shot.first_of_null (p : s.Shot y) (h : s.Room w)
    (a : ℝ) (X : Column) {v : (ℕ → Ω) → UnitTorusOperator}
    (hv : v =ᵐ[ν₀] 0) : (p.blockNorm h a X v).toReal = p.firstNorm h a X := by
  apply congrArg ENNReal.toReal
  unfold Shot.blockNorm
  apply iSup_congr
  intro t
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_of_ae hv] with z hz
  rw [Shot.blockEntry,Shot.blockEntry,Shot.blockRow,Shot.blockRow,Shot.noiseRow,Shot.noiseRow,hz]

namespace FlatTape

/-- The first grid has no active annulus. Its fourth-order remainder
is evaluated from the same paired symbol used in the block recursion. -/
structure Begins (d : FlatTape h Γ I) (b : Bounds) : Prop where
  radius : ∃ θ, Fit A A θ ∧ d.start = Tangent.Radii.radius A A θ 0
  quiet : ∀ X, (d.motion 0 X).response (s.grid.firstFace (d.atTime 0)) =ᵐ[ν₀] 0
  paired : b.F 0 = Shot.firstFourth ((d.shot 0).pairedSymbol h d.around d.start) d.start

variable {x : State} {u₀ : ℝ} {hx : s.Room (-A,x,0)} {b : Bounds} {hu : β ≤ 1/100000000}

theorem Begins.stationary {d : FlatTape hx Γ I}
    (hd : d.Begins b)
    (hf : FirstStationary W φ m B (J/2) A C hu)
    (hi : MeanPath.Interior (s.sample x) P R u₀)
    (hv : Trajectory.Body.Safe β J A x) (fr : s.FreeLevel x)
    (ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20) (hc : C ≤ d.plan.C) :
    StationaryStart ((d.rows b).m 0) ((d.rows b).D 0) ((d.rows b).F 0) d.plan.g d.plan.C := by
  obtain ⟨θ,p,he⟩ := hd.radius
  let σ := Tangent.Radii.radius A A θ 0
  let r := s.scheduled p hu (Nat.zero_le _)
  have heq {t a : ℝ} (q : s.Shot t) (ha : a = σ) (hy : t = Real.log σ) :
      q.massRow hx d.around a = r.massRow hx d.around σ ∧
      q.firstNorm hx a = r.firstNorm hx σ ∧
      Shot.firstFourth (q.pairedSymbol hx d.around a) a =
        Shot.firstFourth (r.pairedSymbol hx d.around σ) σ := by
    subst t a
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨hm,hD,hF⟩ := heq (d.shot 0) he (d.first.trans (congrArg Real.log he))
  have hr : (d.rows b).D 0 = r.firstNorm hx σ := by
    rw [← hD]
    funext X
    exact (d.shot 0).first_of_null hx d.start X (hd.quiet X)
  have h₀ : (s.measurements p hu fr.around b).m 0 = r.massRow hx d.around σ := by
    simp only [measurements,min_eq_left (Nat.zero_le _)]
    rfl
  have hk := (hf.on_level hi hv fr ht p b).widen hc
  rw [h₀] at hk
  rw [hr,d.coupling]
  change StationaryStart ((d.shot 0).massRow hx d.around d.start) _ (b.F 0) x.2.1 _
  rw [hm,hd.paired,hF]
  exact hk

end FlatTape
end Gauge
end Critical.Shield.Method.Vary
