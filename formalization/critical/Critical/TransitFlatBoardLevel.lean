import Critical.TransitFlatBoardTape
import Critical.TransitFlatLayers

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatBoardLevelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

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
  {r : Rules} {rates : Contact.Rates}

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

def FlatBoard.Passes {θ S : ℝ} (b : FlatBoard h θ S)
    (r : Regime C (A₀) θ) (hg : 0 < (w₀).2.1.2.1)
    (hq : (w₀).2.1.2.1^2*(A₀) ≤ 64) (L : ℝ) : Prop :=
  (b.tape r hg hq).LayerTests L

theorem FlatBoard.Passes.survey {θ S : ℝ} {b : FlatBoard h θ S}
    {r : Regime C (A₀) θ} {hg : 0 < (w₀).2.1.2.1}
    {hq : (w₀).2.1.2.1^2*(A₀) ≤ 64} (d : b.Passes r hg hq L)
    (path : g.LevelPath J R T w y a u f) (ht : t ∈ Ioo (0:ℝ) 1) (pt : g.LevelPoint w y f t)
    (hf : g.FreeLevel (levelState j w y f t))
    (hr : EdgeRange W φ m.half B J R (A₀))
    (hK : 1 ≤ K) (hk : K ≤ C)
    (hl : 1 ≤ L) (hp : 400*C*(2400*R+1024/(β/2)^2) ≤ 1601*L)
    (hc : Tangent.Reading.charge ≤ C)
    (hs : Tangent.Reading.charge*(w₀).2.1.2.1 ≤ (A₀)^(-1/8:ℝ)/2) :
    SurveyAt h K C R L := by
  let z := b.tape r hg hq
  have he : z.plan.C = C := rfl
  have e : z.LayerTests L := d
  exact e.survey path ht pt hf hr hK (hk.trans_eq he.symm) he.le hl (by rw [he]; exact hp)
    (hc.trans_eq he.symm) hs (fun _ _ => rfl)
    (b.begins r hg hq z.cubic z.projected) (b.times r hg hq)

end Gauge
end Critical.Shield.Method.Vary
