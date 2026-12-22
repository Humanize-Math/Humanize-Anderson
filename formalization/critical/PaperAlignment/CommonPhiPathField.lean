import PaperAlignment.CommonPhiPathData

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPathFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonPhiPathFieldRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiPathFieldRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400
variable [StandardBorelSpace Ω] [Nonempty Ω]

local notation "Args" => (ℝ × State) × MatrixData



/-- The compact strip is cut out by the peak cap, the bound on xₐ and
the separation of the two matrices. Uniform control of the listed
microscopic estimates is only required inside that cut. -/
theorem phi_motion_field (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
        PathEstimates a hβ θ C J b ha l Z i c Gₐ M') →
      let hj := (terminal_spec a hβ).1
      let hs := (terminal_spec a hβ).2
      IsCompact S ∧ (∃ η > 0, Metric.cthickening η S ⊆ MovingCap.expanded a A x₀) ∧
      (∀ f, ContinuousOn (MovingCap.monitor hj hs (((n:ℝ)^d)⁻¹) f) S) ∧
      ∀ D : Finset UnitTorusL2, (∀ f ∈ D, ‖f‖ ≤ E) → MovingCap.FieldOn hj hs D S θ C d := by
  filter_upwards [phi_stopped_field W φ m hβ hθ hs hE d hₘ hB d₀ hJ hδ ha l Z small] with C hC
  filter_upwards [hC] with b hb
  let m' := Selection.method hB d₀ b m
  filter_upwards [hb] with B hB'
  filter_upwards [hB',phi_moving_strip W φ m' B] with n hn hN
  intro a A hA x₀ hx hx' K hK hi S hu
  obtain ⟨hS,_,he⟩ := (hN a).2 A hA x₀ hx K hK hi
  refine ⟨hS,he,hn a S hS ?_⟩
  intro z hz
  obtain ⟨i,c,Gₐ,M',rfl,hL,hₐ,hsym,hg,hm,hl⟩ := hu z hz
  obtain ⟨hy,hnear⟩ := MovingCap.physical_guards hx' hsym hg hz.2
  exact ⟨i,c,Gₐ,M',rfl,hL,hₐ,hsym,hy,hg,hnear,hm,physical_to_stopped (path_to_physical hl)⟩

#print axioms phi_motion_field
end Critical.Shield.Prescribed
