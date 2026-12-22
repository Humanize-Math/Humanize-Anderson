import PaperAlignment.CommonPhiRefReady
import PaperAlignment.CommonPhiVaryOpen
import PaperAlignment.CommonPhiVaryAverage
import PaperAlignment.CommonPhiInterior

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVarySourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent.Match Lifts
variable [StandardBorelSpace Ω]

theorem phiMovingTest {C E :ℝ} (hC:0≤C) (hE:0≤E) (K:ℝ) (d:ℕ) :
    ∀ᶠ B in atTop, ∀ᶠ n in atTop, ∀ {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
      [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]
    {a : Gauge W φ m B n} {i : Cutoff} {x : State}
      {Gₐ:KineticMatrix} (p : AnchorSite a i x Gₐ) (hG : matrixCube Gₐ (1/128)) (hsym : ∀ l k, Gₐ l k = Gₐ k l) {ρ θ : ℝ} (hρ:0<ρ), ρ<1/32 →
    ∀ {T : Readings MatrixData},
    Chain T C (coefficient Gₐ) n θ x.2.1 →
    (p.interior.phiPlane p.lower p.upper p.matrix).Exclusion (terminalFace a) (expense m K) →
    ∀ X, Ends T C (coefficient Gₐ) n θ x.2.1 X →
      Nonempty (p.interior.SourceTrial p.lower p.upper p.matrix p.index p.arc ν I U
        (velocity n θ X) hρ K (T.D (Tangent.Radii.count n n θ) X)) →
    ∀ f : UnitTorusL2, ‖f‖ ≤ E →
      MovingCap.SmallSlope p.index p.arc (AnchorSite.parameters i x,AnchorSite.coordinates Gₐ)
        (velocity n θ X) ((n^d)⁻¹) f (3 * Real.exp (-n/10)) := by
  filter_upwards [clip_allowance W φ m K] with B hb
  filter_upwards [Interior.moving_average (show 0 ≤ 4*(1+C) by positivity) hE K d hb,
    eventually_ge_atTop (8:ℝ), eventually_ge_atTop (Tangent.cost C + C),
    eventually_ge_atTop (184*(1+C))] with n hu hn hk hm
  intro Γ I U _ _ _ _ ν _ a i x Gₐ p hG hsym ρ θ hρ hr T c hF X hx b f hf
  let v := velocity n θ X
  obtain ⟨t⟩ := b
  have hg : G (0,0,AnchorSite.coordinates Gₐ) = Gₐ := center_matrix (i:=i) (c:=0) hsym
  have ht := AnchorSite.coordinates_small hG
  generalize AnchorSite.coordinates Gₐ = r at ht hg ⊢
  subst Gₐ
  apply MovingCap.small_of_sequences p.index p.arc (d:=p.moving ht)
  intro θ' l y H hH u w hl hy hθ hm'
  have hb : MovingCap.bare (p.moving ht).val = x := by
    change (x.1,Real.sqrt (x.2.1^2),x.2.2) = x
    rw [Real.sqrt_sq p.interior.coupling.le]
  rw [hb] at hy
  exact hu (s:=n/100) (by linarith only [hn]) le_rfl p.interior p.lower p.upper p.matrix
    p.index p.arc hρ p.length (velocity_bound c hx hn hk hm) hF t hr hx.final u w hl hy hθ hm' f hf

end Critical.Shield.Prescribed
