import Critical.MeterVariation
import Critical.MeterSolution

/-! The directional derivative of a meter is obtained from the variation
of the bounded part and the exact kinetic Fourier multiplier. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

def Differential (s : Gauge W φ m B A) (j : ℕ) (w v : Input)
    (E : Set (ℕ → Ω)) (D : (ℕ → Ω) → UnitTorusOperator) : Prop :=
  ∀ a : ℕ → Input × ℝ, Tendsto a atTop (offsets w) →
    ∀ᵐ z ∂(ν₀).restrict E, Tendsto (fun n => (a n).2⁻¹ •
      (s.potentialAt j ((a n).1+(a n).2 • v) z - s.potentialAt j (a n).1 z))
      atTop (𝓝 (D z))

namespace Shot
variable (p : s.Shot y) {v : Input} {E : Set (ℕ → Ω)} {D : (ℕ → Ω) → UnitTorusOperator}

def differential (w v : Input) (D : (ℕ → Ω) → UnitTorusOperator) (z : ℕ → Ω) :=
  -(⟪kineticJet v.2.1 (p.state w z) + D z (p.state w z:UnitTorusL2),
      (p.state w z:UnitTorusL2)⟫_ℂ).re / refValue y^2

theorem regular (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hd : s.Differential (s.grid.firstFace y) w v E D)
    (a : ℕ → Input × ℝ) (ha : Tendsto a atTop (offsets w)) :
    ∀ᵐ z ∂(ν₀).restrict E, Tendsto (fun n => Tangent.change p.sample v (a n) z) atTop
      (𝓝 (p.differential w v D z)) := by
  have hb : Tendsto (fun n => (a n).1) atTop (𝓝 w) := offsets_base.comp ha
  have hm : Tendsto (fun n => (a n).1+(a n).2 • v) atTop (𝓝 w) := (offsets_move v).comp ha
  filter_upwards [hd a ha,ae_restrict_of_ae (continuous_seq p.bound hw hb),
    ae_restrict_of_ae (continuous_seq p.bound hw hm)] with z hz h₁ h₂
  obtain ⟨hu,hj⟩ := p.continuity z hw hb h₁ v.2.1
  have hx := (p.continuity z hw hm h₂ v.2.1).1
  have hc : Continuous (fun p : UnitTorusOperator × UnitTorusL2 => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hv := (hc.tendsto _).comp (hz.prodMk_nhds hu)
  have he := (Complex.continuous_re.tendsto _).comp
    ((hj.add hv).inner (𝕜 := ℂ) hx)
  apply (he.neg.div_const (refValue y^2)).congr'
  filter_upwards [hb.eventually hw,hm.eventually hw,ha.eventually self_mem_nhdsWithin]
    with n hn hg ht
  exact (p.variation hn hg (show (a n).2 ≠ 0 from ht) z).symm

end Shot
end Gauge
end Critical.Shield.Method.Vary
