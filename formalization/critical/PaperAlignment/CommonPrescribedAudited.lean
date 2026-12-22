import PaperAlignment.CommonPrescribedCell
import PaperAlignment.CommonPrescribedUniform
import PaperAlignment.CommonPrescribedSite

/-! A single direction and all tests on the physical prescribed plane.
The remaining input is grouped by the three distinct probabilistic tasks. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedAuditedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

open Tangent.Match Lifts
variable {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]

theorem anchor_test {C E :ℝ} (hC:0≤C) (hE:0≤E) (K:ℝ) (d:ℕ) :
    ∀ᶠ B in atTop, ∀ᶠ n in atTop, ∀ {a : Gauge W φ m B n} {i : Cutoff} {x : State}
      {Gₐ:KineticMatrix} (p : AnchorSite a i x Gₐ) {ρ θ : ℝ} (hρ:0<ρ), ρ<1/32 →
    ∀ {T : Readings MatrixData},
    Chain T C (coefficient Gₐ) n θ x.2.1 →
    (p.interior.plane p.lower p.upper p.matrix).Exclusion (terminalFace a) (expense m K) →
    (∀ X, Ends T C (coefficient Gₐ) n θ x.2.1 X →
      Nonempty (p.interior.TransportTrial p.lower p.upper p.matrix p.index p.arc ν I U
        (velocity n θ X) hρ K (T.D (Tangent.Radii.count n n θ) X))) →
    ∃ X, Ends T C (coefficient Gₐ) n θ x.2.1 X ∧ ∀ f : UnitTorusL2, ‖f‖ ≤ E →
      let b := p.interior.path p.matrix p.index p.arc (velocity n θ X)
      Filter.limsup (fun t => dist ((b t).average Q₀ ((n^d)⁻¹) f)
        ((b 0).average Q₀ ((n^d)⁻¹) f) / |t|) (𝓝[≠] 0) ≤ 2 * Real.exp (-n/10) := by
  filter_upwards [clip_allowance W φ m K] with B hb
  filter_upwards [physical_direction (W:=W) (φ:=φ) (m:=m) (B:=B) (ν:=ν) (I:=I)
      (U:=U) hC hE d, Interior.cell_trial (ν:=ν) (I:=I) (U:=U) K E d hb,
    eventually_ge_atTop (8:ℝ), eventually_ge_atTop (Tangent.cost C + C),
    eventually_ge_atTop (184*(1+C))] with n he hu hn hk hm
  intro a i x Gₐ p ρ θ hρ hr T c hF b
  refine he (s:=n/100) (by linarith) p.interior p.lower p.upper p.index p.arc p.matrix hρ hr c ?_
  intro X hx
  obtain ⟨t⟩ := b X hx
  exact hu (s:=n/100) (by linarith only [hn]) le_rfl p.interior p.lower p.upper p.matrix
    p.index p.arc hρ p.length (velocity_bound c hx hn hk hm) hF t

#print axioms anchor_test
end Critical.Shield.Prescribed
