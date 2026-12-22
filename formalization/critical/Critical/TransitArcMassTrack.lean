import Critical.TransitArcMassSlope

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMassTrackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open TwoLoop.Return LinearFlow


open Reset
variable {η C D E : ℝ} {x : State}
local notation "c₀" => Contact (Space Ω) β

open Alarm.Mass.Force
variable {U γ : ℝ}





open Shot
variable [StandardBorelSpace Ω] [Nonempty Ω]


def StepFee (β M y η d E : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ 3*(n:ℝ)*Real.exp (-(η*M)/60) + 3*d*columnError β M y +
    d/(n:ℝ)*columnCeiling β ≤ E

variable {d a b : ℝ}

def MassTrack (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R M η : ℝ) : Prop :=
  ∀ {s : Gauge W φ m B M} {x : State} {a b y L E N D : ℝ},
    Trajectory.Body.Safe β J M x → a ≤ b → s.Shot y → -M/100 ≤ y → y ≤ -3 →
    M ≤ L → y ≤ -(η*M)/2 →
    (∀ c ∈ Icc a b, Trajectory.Body.Safe β J M (c,x.2) ∧ Through (s.sample (c,x.2)) P y R) →
    StepFee β M y η (b-a) D → Meter.AbsoluteCost N (L^108) D E →
      ∃ u v : c₀, Solution (s.sample (a,x.2)) (s.grid.firstFace y) y u ∧
        Solution (s.sample (b,x.2)) (s.grid.firstFace y) y v ∧
        Meter.LowChange (supply P) N (switchModes u y) (switchModes v y) E

theorem mass_tracks (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hj : 0 < J)
    (hr : 40 ≤ R) (hu : 12*R ≤ U) (h : Shield.Spatial.ScarceAt W φ m 2 B J U)
    (hv : ∀ᶠ M in atTop, Reset.Available W φ m B J U M)
    (hb : β ≤ η) (hη : η ≤ 1) :
    ∀ᶠ M in atTop, MassTrack W φ m B J R M η := by
  filter_upwards [prepare_mass hg hj hr hu h hv,mass_slope P q (q.beta.trans_le hb) hη]
    with M hp hs s x a b y L E N D hx hab p hy ht hl ht' hc hF hE
  have ha := left_mem_Icc.mpr hab
  have hb' := right_mem_Icc.mpr hab
  have hm (t : ℝ) (hz : t ∈ Icc a b) :
      ∃ u c, PreparedMass W s (t,x.2) y η (L^108) c u :=
    hp (hc _ hz).1 p hy ht hl hb (hc _ hz).2
  haveI : Nonempty (Contact (Space Ω) β) := ⟨(hm a ha).choose⟩
  choose! u c huc using hm
  let G := fun t => switchModes (u t) y
  have h₀ : Meter.SlopeRange (supply P) G c a b (columnCeiling β)
      (Real.exp (-(η*M)/60)) (columnError β M y) := by
    refine ⟨fun t hh => (huc t hh).column.1,?_⟩
    intro r hr' t ht''
    have h₁ := huc r hr'
    have h₂ := huc t ht''
    exact hs (actual_schedule s (r,x.2)) (actual_schedule s (t,x.2))
      (mass_offset s hx (hc _ hr').1.mass (hc _ ht'').1.mass) (p.sample_face _)
      h₁.solves h₂.solves h₁.near h₂.paid ht' h₁.moment h₁.column
  obtain ⟨n,hn,he⟩ := hF
  obtain ⟨_,h'⟩ := h₀.pair hab hn he
  exact ⟨_,_,(huc a ha).solves,(huc b hb').solves,h'.change hE
    (huc a ha).moment.fourth (huc b hb').moment.fourth⟩

end Gauge
end Critical.Shield.Method.Vary
