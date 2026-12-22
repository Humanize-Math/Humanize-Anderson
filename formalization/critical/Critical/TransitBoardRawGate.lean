import Critical.TransitBoardRawAll
import Critical.TransitBoardJumpSafety
import Critical.TransitBoardJumpAt
import Critical.TransitBoardJumpLaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardRawGateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 870000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}


variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




open Trajectory (RightSlope)


variable {X H : ℝ}
local notation "A₀" => scale (j+1)
local notation "t₀" => -(β/2) * A₀
local notation "cost₀" => naturalSize (j+1) w y
local notation "w₀" => levelInput j w y f t
local notation "v₀" => Prod.fst (Prod.snd (levelVelocity j w y f t))
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h : g.Room (levelInput j w y f t)}

variable {C : ℝ}

open Tangent.Radii
open Tangent.Cylindrical.Local.Lattice


namespace Board

theorem SensorSetup.raw_gate {u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hl : ∀ᶠ A in atTop, JumpSlopeLaw W φ m B A)
    (hs : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∀ᶠ S in atTop, ∀ᶠ A in atTop, SwitchAt W φ m B J R θ S A) :
    ∀ᶠ R in atTop, RawJumpRates W φ m B R := by
  filter_upwards [hs] with R hs
  unfold RawJumpRates
  filter_upwards [hs,full_safe family hh hB hδ hβ hT hsc g.half R] with J hs hsafe
  intro θ hθ hu
  filter_upwards [hs θ hθ hu] with S hs
  filter_upwards [hs,hl,hsafe] with A hs hl hsafe
  intro s x v u t H σ f h p _hgood _hend hi hx hf hg hq hg' hH _hσ hHσ hkin hv hft hder
    r X _hne hfactor hD i hti hj heq
  have he : forward r x.2.1 X = -((0,v,0):Input) :=
    fixedColumn_eq (p.grid.fit.pos (Nat.zero_le _)) hg _
  have hxv : ‖forward r x.2.1 X‖ ≤ Real.exp (4*A)*H := by
    rwa [he,norm_neg]
  have hcommon : FlatBoard.CommonDecision h :=
    ⟨fun v _ hi z => (h.frozenJet_eq hi v _ z).symm,
      fun i hi => (h.contact_sensor hi.le (s.grid.arc_right i)).symm,
      fun _ hi => h.mask_sensor hi,fun _ hi => h.vectorRate_sensor hi,fun _ hi => h.rate_sensor hi⟩
  have hthrough : Through (s.sample x) P (-β*A) R :=
    fun i hi' y hy _ => (hi.bound i hi' y hy).le
  have hraw := hs p hx hthrough hcommon (by linarith only [hq]) hg'
    (X:=X) hH hxv hfactor hD hti hj heq
  refine hl (r₀:=r) (σ:=σ) (H:=H) h X f hi hx hf (hsafe hi hx h) hg' hH hHσ ?_
    hxv hft ?_ hj heq hraw
  · rw [he]
    change 48*(1024/β^2)*‖-v.2.2‖ ≤ σ
    rwa [norm_neg]
  · rwa [he,neg_neg]

end Board
end Gauge
end Critical.Shield.Method.Vary
