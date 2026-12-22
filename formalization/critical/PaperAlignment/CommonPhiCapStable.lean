import PaperAlignment.CommonPhiCapPhysical

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCapStableFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix Lifts Tangent.Radii
open scoped ContinuousMap
namespace AnchorSite
variable {i : Cutoff} (p : AnchorSite a i x Gₐ) {θ : ℝ} (fit : Fit n n θ) (hβ : β ≤ 1/100)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "ρ₀" => p.interior.phiPlane p.lower p.upper p.matrix

open PhysicalCap
local notation "Bare" => ℝ × State

def parameters (i : Cutoff) (x : State) : Bare :=
  (i.length,x.1,x.2.1^2,x.2.2)

theorem parameters_chart : fromVariance (parameters i x) = p.chart.val := by
  change input i.length (x.1,Real.sqrt (x.2.1^2),x.2.2) = input i.length x
  rw [Real.sqrt_sq p.interior.coupling.le]

theorem parameters_inside : interiorPoint a p.matrix (parameters i x) := by
  refine ⟨sq_pos_of_pos p.interior.coupling,?_⟩
  rw [p.parameters_chart]
  exact p.chart.property

theorem parameters_closed (A x₀ : ℝ) (h : x.2.1 = coupling i.strength i.ε) :
    parameters i x ∈ PhysicalCap.physical a p.matrix A x₀ ↔
      (p.peakCap ≤ 3*A/4*x.2.1^2 ∧ |i.y * Real.sqrt Gₐ.det/i.length-1| ≤ 3*x₀/4) ∧
        ∀ k l, |G x k l - Gₐ k l| ≤ (n^4)⁻¹/2 := by
  rw [← p.chart_core A x₀ h]
  constructor
  · rintro ⟨_,v,hv,he⟩
    have hu : v = p.chart := Subtype.ext (he.trans p.parameters_chart)
    exact hu ▸ hv
  exact fun hv => ⟨sq_pos_of_pos p.interior.coupling,p.chart,hv,p.parameters_chart.symm⟩

theorem parameters_open (A x₀ : ℝ) (h : x.2.1 = coupling i.strength i.ε) :
    parameters i x ∈ expanded a p.matrix A x₀ ↔
      (p.peakCap < A*x.2.1^2 ∧ |i.y * Real.sqrt Gₐ.det/i.length-1| < x₀) ∧
        ∀ k l, |G x k l - Gₐ k l| < (n^4)⁻¹ := by
  rw [← p.chart_room A x₀ h]
  constructor
  · rintro ⟨_,v,hv,he⟩
    have hu : v = p.chart := Subtype.ext (he.trans p.parameters_chart)
    exact hu ▸ hv
  exact fun hv => ⟨sq_pos_of_pos p.interior.coupling,p.chart,hv,p.parameters_chart.symm⟩
end AnchorSite

open PhysicalCap

/-- At fixed Gₐ the three closed constraints cut out a compact set,
and *one* positive enlargement stays in all the strict constraints.
All radii and both sides of each insertion use the actual Φ evolution. -/
theorem phi_compact_strip (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
    ∀ {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/8)),
    ∀ A > 0, ∀ x₀ > 0, ∀ K : Set (ℝ × State), IsCompact K →
    (∀ u ∈ K, interiorPoint a hₐ u) →
    IsCompact (K ∩ PhysicalCap.physical a hₐ A x₀) ∧ IsOpen (expanded a hₐ A x₀) ∧
    ∃ η > 0, Metric.cthickening η (K ∩ PhysicalCap.physical a hₐ A x₀) ⊆ expanded a hₐ A x₀ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Gauge.account W φ m B)] with n hn
  intro a Gₐ hₐ A hA x₀ hx K hK hi
  exact compact_tube (hn a) hA hx hK hi

#print axioms phi_compact_strip
end Critical.Shield.Prescribed
