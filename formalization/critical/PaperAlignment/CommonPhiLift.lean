import PaperAlignment.CommonPhiJoint

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem phiSupplyTest {C E :ℝ} (hC:0≤C) (hE:0≤E) (K:ℝ) (d:ℕ) :
    ∀ᶠ B in atTop, ∀ᶠ n in atTop, ∀ {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
      [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]
    {a : Gauge W φ m B n} {i : Cutoff} {x : State}
      {Gₐ:KineticMatrix} (p : AnchorSite a i x Gₐ) {ρ θ : ℝ} (hρ:0<ρ), ρ<1/32 →
    ∀ {T : Readings MatrixData},
    Chain T C (coefficient Gₐ) n θ x.2.1 →
    (p.interior.phiPlane p.lower p.upper p.matrix).Exclusion (terminalFace a) (expense m K) →
    ∀ X, Ends T C (coefficient Gₐ) n θ x.2.1 X →
      Nonempty (p.interior.SourceTrial p.lower p.upper p.matrix p.index p.arc ν I U
        (velocity n θ X) hρ K (T.D (Tangent.Radii.count n n θ) X)) →
    ∀ f : UnitTorusL2, ‖f‖ ≤ E →
      let b := p.interior.phiPath p.matrix p.index p.arc (velocity n θ X)
      Filter.limsup (fun t => dist ((b t).average (normalProduct (Seed.product P)) ((n^d)⁻¹) f)
        ((b 0).average (normalProduct (Seed.product P)) ((n^d)⁻¹) f) / |t|) (𝓝[≠] 0) ≤ 2 * Real.exp (-n/10) := by
  filter_upwards [clip_allowance W φ m K] with B hb
  filter_upwards [Exposure.batch_flexible (P:=Seed.product P) (show 0 ≤ 4*(1+C) by positivity) hE d,
    Interior.phiSourceTrial K E d hb,
    eventually_ge_atTop (8:ℝ), eventually_ge_atTop (Tangent.cost C + C),
    eventually_ge_atTop (184*(1+C))] with n he hu hn hk hm
  intro Γ I U _ _ _ _ ν _ a i x Gₐ p ρ θ hρ hr T c hF X hx b f hf
  let v := velocity n θ X
  let h := p.interior
  let b₀ := h.phiPath p.matrix p.index p.arc v
  obtain ⟨t⟩ := b
  obtain ⟨r⟩ := hu (s:=n/100) (by linarith only [hn]) le_rfl h p.lower p.upper p.matrix
    p.index p.arc hρ p.length (velocity_bound c hx hn hk hm) hF t
  have hn' := a.pos
  have hσ : 0 < (n^d)⁻¹ := by positivity
  have hsym : ∀ᶠ u in 𝓝 (0:ℝ), ∃ g : matrixCube (G (x+u • v)) (1/8),
      ((b₀ u).onSource W).bare.ref.D = (matrixKinetic (G (x+u • v)) g).D :=
    h.phiPathSymbol p.matrix p.index p.arc v
  let F := fun t => (b₀ t).onSource W
  have hh : ∀ z, ‖(F 0).bare.V z‖ ≤ q.setup.potential/a.startTime := by
    unfold F b₀
    rw [h.phiPathZero]
    exact fun z => h.allowed.phiBounded p.matrix p.index (restore W z)
  have hs : StronglyMeasurable (F 0).resolved := by
    unfold F b₀
    rw [h.phiPathZero]
    exact Exposure.strong _ ((h.allowed.phiStrongPre p.matrix _).comp_measurable (restore_measurable W))
  have hi := he (s:=n/100) (by linarith only [hn]) hρ hr F hsym hh hs hx.final r f hf
  have ha (t : ℝ) : (F t).average (Seed.product P) ((n^d)⁻¹) f =
      (b₀ t).average (normalProduct (Seed.product P)) ((n^d)⁻¹) f :=
    h.phiRestoredPath p.matrix p.index p.arc v t hσ f
  simp_rw [ha] at hi
  exact hi

#print axioms phiSupplyTest
end Critical.Shield.Prescribed
