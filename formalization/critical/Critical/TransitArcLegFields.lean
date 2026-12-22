import Critical.TransitArcLegUnit
import Critical.TransitArcSpreadEnd

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegFieldsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}

theorem noise_legs (ht : 0 < t) (hd : 0 < D)
    (hx : NoiseLeg W p (smoothColumn a₀ d t (line a s)) (t*K*η⁻¹) D κ)
    (hy : NoiseLeg W p (smoothEnergy a₀ d t (line a s) (-a)) (K*‖a‖*η⁻¹) D κ)
    (hq : NoiseLeg W p (fun z => stripHeat a₀ t (Q z e₀)) (t^2*K*σ) D κ)
    (hc : NoiseLeg W p (smoothCross a₀ t (line a s) (-a) Q) (K*‖a‖*σ) D κ) :
    ThermalLegs ν₀ a₀ p d a s Q η σ K D κ := by
  have hw := Real.sqrt_pos.mpr ht
  have hu := NoiseLeg.unit W p ht D κ
  exact ⟨hu.legs hx hw hd,hx.legs hy hw hd,hu.legs hq hw hd,hx.legs hc hw hd⟩

theorem noise_end (ht : 0 < t) (hh : LegPrices K D κ Z)
    (hx : NoiseLeg W p (smoothColumn a₀ d t a) (t*K*(Real.sqrt N)⁻¹) D κ)
    (hy : NoiseLeg W p (smoothEnergy a₀ d t a L) (K*‖L‖*(Real.sqrt N)⁻¹) D κ) :
    EndLegs ν₀ d t a L N Z :=
  ⟨a₀,p,K,D,κ,hh,hx.legs hy (Real.sqrt_pos.mpr ht) hh.width⟩

end Critical.LinearFlow.Meter
