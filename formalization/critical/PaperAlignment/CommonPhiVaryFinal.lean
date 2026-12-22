import PaperAlignment.CommonPhiRefPaper
import PaperAlignment.CommonPhiVarySystem

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiVaryFinalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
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
open Alarm Method
open scoped ScoreNoise ContinuousMap ENNReal
open Tangent.Cylindrical
set_option synthInstance.maxHeartbeats 150000
local instance commonPhiVaryFinalRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiVaryFinalRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400
variable [StandardBorelSpace Ω] [Nonempty Ω]

local notation "Args" => (ℝ × State) × MatrixData
/-- Joint compactness, continuity and the physical choice of a smooth field.
The three remaining estimates at each point enter only the proof of viability. -/
theorem phi_moving_fields (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J α : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ) {Cₘ : ℝ} (hₘ : 0 < Cₘ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
    (small : ∀ i, Tendsto (Z i) atTop (𝓝 0)) :
    ∀ᶠ C : ℝ in atTop,
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
    (∀ A > 0, ∀ x₀ > 0, ∀ K : Set Args, IsCompact K → K ⊆ MovingCap.admissible a →
      IsCompact (K ∩ MovingCap.physical a A x₀) ∧ IsOpen (MovingCap.expanded a A x₀) ∧
      ∃ η > 0, Metric.cthickening η (K ∩ MovingCap.physical a A x₀) ⊆ MovingCap.expanded a A x₀) ∧
    (let hj := (terminal_spec a hβ).1
     let hs := (terminal_spec a hβ).2
     (∀ f, ContinuousOn (MovingCap.monitor hj hs (((n:ℝ)^d)⁻¹) f) (MovingCap.admissible a)) ∧
     ∀ K : Set Args, IsCompact K → K ⊆ MovingCap.admissible a → K ⊆ MovingCap.viable a C θ E d →
       ∀ D : Finset UnitTorusL2, (∀ f ∈ D, ‖f‖ ≤ E) → MovingCap.FieldOn hj hs D K θ C d) ∧
      ∀ i : Cutoff, i.length ∈ Set.Icc (n:ℝ) (n+1:ℝ) →
      ∀ Gₐ : KineticMatrix, matrixCube Gₐ (1/128) → (∀ l k, Gₐ l k = Gₐ k l) →
      |i.y*Real.sqrt Gₐ.det/i.length - 1| ≤ 1/4 →
      ∀ M' : KineticMatrix, (∀ a b, M' a b = M' b a) →
      (∀ l k, |M' l k - Gₐ l k| ≤ ((n:ℝ)^4)⁻¹) →
      ∀ c : ℝ, |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2 →
        ∃ p : AnchorSite a i (center i c M') Gₐ,
          let r := p.interior.allowed.data
          r.i = i ∧ r.c = c ∧ r.G = M' ∧
          let z := (AnchorSite.parameters i (center i c M'),AnchorSite.coordinates Gₐ)
          z ∈ MovingCap.admissible a ∧
          (∀ A x₀, z ∈ MovingCap.physical a A x₀ ↔
            (p.peakCap ≤ 3*A/4*(coupling i.strength i.ε)^2 ∧
              |i.y * Real.sqrt Gₐ.det/i.length-1| ≤ 3*x₀/4) ∧
            ∀ k l, |M' k l - Gₐ k l| ≤ ((n:ℝ)^4)⁻¹/2) ∧
          (∀ A x₀, z ∈ MovingCap.expanded a A x₀ ↔
            (p.peakCap < A*(coupling i.strength i.ε)^2 ∧
              |i.y * Real.sqrt Gₐ.det/i.length-1| < x₀) ∧
            ∀ k l, |M' k l - Gₐ k l| < ((n:ℝ)^4)⁻¹) ∧
          ∃ (fit : Tangent.Radii.Fit (n:ℝ) n θ) (hy : a.Account (Real.exp (2*(n:ℝ)))),
          ∀ point : ℕ → Tangent.Match.Velocity MatrixData → ℝ, ∀ hp : ∀ j X, 0 ≤ point j X,
          let t := p.physicalTable fit hβ hy point hp
          let T := t.physicalReadings
          ∀ {ρ : ℝ} (hρ : 0 < ρ), ∀ hr : ρ < 1/32,
          t.Expansions φ Gₐ C i.length c (coupling i.strength i.ε) →
          (p.interior.phiPlane p.lower p.upper p.matrix).EarlierBudget (terminalFace a)
            (expense m (sourceExponent m)) J b ha l Z →
          (∀ X, Selected T C (coefficient Gₐ) n (coupling i.strength i.ε) X →
            Ends T C (coefficient Gₐ) n θ (coupling i.strength i.ε) X →
            Nonempty (p.KernelTrial
              (velocity n θ X) hρ hr (T.D (Tangent.Radii.count n n θ) X))) →
          z ∈ MovingCap.viable a C θ E d := by
  filter_upwards [phi_strict_window W φ m hβ hθ hs hE d hₘ hB d₀ hJ hδ ha l Z small,eventually_ge_atTop (0:ℝ)] with C hC hpos
  filter_upwards [hC] with b hb
  let m' := Selection.method hB d₀ b m
  filter_upwards [hb] with B hB'
  filter_upwards [hB',phi_moving_strip W φ m' B,
    tendsto_natCast_atTop_atTop.eventually (Gauge.account W φ m' B)] with n hn hN hX
  intro a
  have hn' := a.pos
  refine ⟨(hN a).2,⟨fun f => MovingCap.monitor_continuous _ _ (hX a) (by positivity) f,
    fun _ hK hi hv D hD => MovingCap.field_on (hX a) hpos hK hi hv D hD _ _⟩,?_⟩
  intro i hi Gₐ hₐ hsym hx M' hg hnear c hm
  obtain ⟨p,hi',hc,hg',hp⟩ := hn a i hi Gₐ hₐ hsym hx M' hg hnear c hm
  have he := p.coordinates_physical hₐ hsym rfl
  obtain ⟨fit,hy,hu⟩ := hp
  refine ⟨p,hi',hc,hg',(he 1 1).1,?_,?_,fit,hy,?_⟩
  · intro A x₀
    have hh := (he A x₀).2.1
    rw [center_matrix hg] at hh
    exact hh
  · intro A x₀
    have hh := (he A x₀).2.2
    rw [center_matrix hg] at hh
    exact hh
  intro point hpoint t T ρ hρ hr hex hf hh
  exact ⟨i,center i c M',Gₐ,p,hsym,hx,rfl,hu point hpoint hρ hr hex hf hh⟩

#print axioms phi_moving_fields
end Critical.Shield.Prescribed
