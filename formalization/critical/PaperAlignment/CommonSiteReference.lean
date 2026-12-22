import PaperAlignment.CommonRecenterReading

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSiteReferenceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Reset LinearFlow LinearFlow.Meter
variable {c₀ : Contact (Space Ω) β}

def atState (y : Contact (Space Ω) β) (hx : ‖kinetic x‖ ≤ 1/8) (hz : ‖kinetic z‖ ≤ 1/8)
    (ha : y.a.ω = matrixSymbol (G x)) (hd : ∀ i j, |G x i j - G z i j| ≤ β/256) :
    Reference y := by
  refine ⟨G z,cube z hz,G x,cube x hx,?_,hd⟩
  generalize y.a = a at ha ⊢
  cases a with
  | mk ω lower upper =>
    change ω = _ at ha
    subst ω
    rfl

theorem frozen_measured (p : Reference c₀) (hx : ‖kinetic x‖ ≤ 1/8) (hp : p.G = G x)
    (k : Grid 4) :
    ordinary c₀.b (radiusTime (-c₀.s)) (kinetic x) k = p.measureAt p.G k := by
  have ht := Mass.pos (-c₀.s)
  have he : Meter.screen (radiusTime (-c₀.s)) (kinetic x) = p.heat.L c₀.s := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext j
    rw [Meter.screen,Meter.harmonics_repr (Meter.shift_sum ht hx),
      RealAxis.HeatSymbol.L,torusFourierMultiplier_repr,
      show p.heat.ω = matrixSymbol (G x) by rw [←hp]; rfl]
    rfl
  have hs : Meter.Secure c₀.b (radiusTime (-c₀.s)) (kinetic x) (c₀.S/(β/2)) := by
    refine ⟨ht,hx,div_pos c₀.positive (half_pos c₀.pos),?_⟩
    intro w f
    rw [he,div_mul_eq_mul_div,le_div_iff₀ (half_pos c₀.pos),mul_comm _ (β/2)]
    have hl := p.lower w f
    rw [div_mul_eq_mul_div,div_le_iff₀ c₀.positive,mul_comm _ c₀.S] at hl
    exact hl
  funext w
  have hu := (hs.solve w).1
  rw [he] at hu
  rw [ordinary,hu.unique (p.inverse w),Reference.measureAt,hp]
  rfl

end Gauge
end Critical.Shield.Method.Vary
