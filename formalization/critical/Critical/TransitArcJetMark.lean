import Critical.TangentThermalPoint
import Critical.TransitArcJetPair
import Critical.TransitArcJetLift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body Collar
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate ContDiff
local instance arcKineticMarkInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
local notation "State" => Trajectory.Body
local notation "H" => UnitTorusL2
local notation "D₀" => UnitTorusDomain

namespace Gauge
namespace Shot

open Tangent.Cubic.Warm
local notation "Op" => UnitTorusOperator
variable {Z : Type} [MeasurableSpace Z] {δ ε B R L : ℝ} (a : Contact Z δ)
variable (hu : a.S ≤ 1) (E : Set Z) (M : Z → Op) (v : State)

theorem sample_read (p : Ends) (z : Z) (hz : z ∈ E) :
    (probeRead a hu E M v (Tangent.Cubic.Warm.sample p)).tangent z =
      -⟪a.G z (markedSource a p.1),
        kineticJet v (lift a z (markedSource a p.2)) + M z (a.G z (markedSource a p.2))⟫_ℂ := by
  have he := adjusted_read a hu E M 0 v 0 p z hz
  simp only [adjustedProbe,Complex.ofReal_zero,zero_mul,sub_zero,zero_smul] at he
  exact he

def ShotTail (a : Contact Z δ) (z : Z) (L R ε : ℝ) :=
  ∀ x : UnitTorus,
    let f := markedSource a x
    ‖a.G z f‖ ≤ L ∧ ‖torusFreeGenerator 1 (lift a z f)‖ ≤ L ∧
    ∃ u : D₀, Screen.Supported u (testing R x) ∧ ‖a.G z f-(u:H)‖ ≤ ε

theorem sample_distant (p : Ends) (z : Z) (hz : z ∈ E)
    (hR : 0 < R) (hd : 257*R < dist p.1 p.2) (d : Rings.Gate p.1 (2*R) B)
    (hl : 1 ≤ L) (hk : d.k ≤ L) (hε : ε ≤ L) (ht : ShotTail a z L R ε)
    (hm : ∀ {f g : D₀}, Screen.Supported f (testing R p.1) →
      Screen.Supported g (testing R p.2) → ⟪(f:H),M z (g:H)⟫_ℂ = 0) :
    ‖(probeRead a hu E M v (Tangent.Cubic.Warm.sample p)).tangent z‖ ≤
      40*L^2*ε*(‖kinetic v‖+‖M z‖) := by
  obtain ⟨h₁,h₂,u,hu₀,hu'⟩ := ht p.1
  obtain ⟨h₃,h₄,u',hv₀,hv'⟩ := ht p.2
  rw [sample_read a hu E M v p z hz]
  exact JetCut.pair (u:=lift a z (markedSource a p.1)) (v:=lift a z (markedSource a p.2))
    v (M z) hR hd d hl hk hε hu₀ hv₀ hu' hv' h₂ h₄ h₁ h₃ (hm hu₀ hv₀)

end Shot
end Gauge
end Critical.Shield.Method.Vary
