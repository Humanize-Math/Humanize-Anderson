import PaperAlignment.CommonPhiPathResponse
import PaperAlignment.CommonPhiPathField

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPathCompactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonPhiPathCompactRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiPathCompactRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400
variable [StandardBorelSpace Ω] [Nonempty Ω]

local notation "Args" => (ℝ × State) × MatrixData


open Tangent Tangent.Cylindrical.Channel
variable {i : Cutoff} {θ ρ : ℝ} (p : AnchorSite a i x Gₐ)
/-- Actual annular rotations and the measured L^128 kernel norms.
There is no independent array of bounds on those norms. -/
def MotionEstimates (a : Gauge W φ m B n) (hβ : β ≤ 1/100)
    (θ C J : ℝ) (b : ℕ) {α : ℝ} (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
    (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix) : Prop :=
  ∀ (p : AnchorSite a i (center i c M') Gₐ) (fit : Tangent.Radii.Fit n n θ)
    (hy : a.Account (Real.exp (2*n))),
  (p.interior.phiPlane p.lower p.upper p.matrix).PhysicalUpper (terminalFace a)
      (expense m (sourceExponent m)) J b ha l Z ∧
  ∃ (ρ : ℝ) (hρ : 0 < ρ) (hr : ρ < 1/32) (R : p.Rotations θ),
    let t := p.physicalTable fit hβ hy
      (AnchorSite.measuredD fit hβ hρ hr R) (AnchorSite.measuredD_nonneg fit hβ hρ hr R)
    t.Expansions φ Gₐ C i.length c (coupling i.strength i.ε)

theorem motion_to_path {C J α c : ℝ} {M' : KineticMatrix}
    {hβ : β ≤ 1/100} {b : ℕ} {ha : 0 < α} {l : Direct.List} {Z : ℕ → ℕ → ℝ} {i : Cutoff}
    (h : MotionEstimates a hβ θ C J b ha l Z i c Gₐ M') :
    PathEstimates a hβ θ C J b ha l Z i c Gₐ M' := by
  intro p fit hy
  obtain ⟨hf,ρ,hρ,hr,R,hex⟩ := h p fit hy
  exact ⟨hf,ρ,hρ,hr,R,AnchorSite.finite_schedule fit hβ hρ hr R,hex⟩

/-- The compact strip is cut out by the peak cap, the bound on xₐ and
the separation of the two matrices. Uniform control of the listed
microscopic estimates is only required inside that cut. -/
theorem phi_measured_field (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J α : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ) {Cₘ : ℝ} (hₘ : 0 < Cₘ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
    (small : ∀ i, Tendsto (Z i) atTop (𝓝 0)) :
    ∀ᶠ C : ℝ in atTop,
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
      ∀ A > 0, ∀ x₀ > 0, x₀ ≤ 1/3 →
      ∀ K : Set Args, IsCompact K → K ⊆ MovingCap.admissible a →
      let S := K ∩ MovingCap.physical a A x₀
      (∀ z ∈ S, ∃ (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        z = (AnchorSite.parameters i (center i c M'),AnchorSite.coordinates Gₐ) ∧
        i.length ∈ Set.Icc (n:ℝ) (n+1:ℝ) ∧
        matrixCube Gₐ (1/128) ∧ (∀ l k, Gₐ l k = Gₐ k l) ∧ (∀ l k, M' l k = M' k l) ∧
        |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2 ∧
        MotionEstimates a hβ θ C J b ha l Z i c Gₐ M') →
      let hj := (terminal_spec a hβ).1
      let hs := (terminal_spec a hβ).2
      IsCompact S ∧ (∃ η > 0, Metric.cthickening η S ⊆ MovingCap.expanded a A x₀) ∧
      (∀ f, ContinuousOn (MovingCap.monitor hj hs (((n:ℝ)^d)⁻¹) f) S) ∧
      ∀ D : Finset UnitTorusL2, (∀ f ∈ D, ‖f‖ ≤ E) → MovingCap.FieldOn hj hs D S θ C d := by
  filter_upwards [phi_motion_field W φ m hβ hθ hs hE d hₘ hB d₀ hJ hδ ha l Z small] with C hC
  filter_upwards [hC] with b hb
  filter_upwards [hb] with B hB'
  filter_upwards [hB'] with n hn
  intro a A hA x₀ hx hx' K hK hi S hu
  refine hn a A hA x₀ hx hx' K hK hi ?_
  intro z hz
  obtain ⟨i,c,Gₐ,M',he,hL,hₐ,hsym,hg,hm,hl⟩ := hu z hz
  exact ⟨i,c,Gₐ,M',he,hL,hₐ,hsym,hg,hm,motion_to_path hl⟩

#print axioms phi_measured_field
end Critical.Shield.Prescribed
