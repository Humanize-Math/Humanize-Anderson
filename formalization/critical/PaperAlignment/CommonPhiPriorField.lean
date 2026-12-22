import PaperAlignment.CommonPhiPriorWindow
import PaperAlignment.CommonPhiVarySystem

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPriorFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonPhiPriorFieldRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiPriorFieldRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400
variable [StandardBorelSpace Ω] [Nonempty Ω]

local notation "Args" => (ℝ × State) × MatrixData

/-- The outstanding inequalities at a physical configuration. The site,
the scale partition and the integrability allowance are supplied by the
construction. Neither a direction nor a differentiability estimate is an input. -/
def StoppedEstimates (a : Gauge W φ m B n) (hβ : β ≤ 1/100)
    (θ C J : ℝ) (b : ℕ) {α : ℝ} (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
    (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix) : Prop :=
  ∀ (p : AnchorSite a i (center i c M') Gₐ) (fit : Tangent.Radii.Fit n n θ)
    (hy : a.Account (Real.exp (2*n))),
  ∃ (point : ℕ → Tangent.Match.Velocity MatrixData → ℝ) (hp : ∀ j X, 0 ≤ point j X),
  let t := p.physicalTable fit hβ hy point hp
  let T := t.physicalReadings
  ∃ (ρ : ℝ) (hρ : 0 < ρ) (hr : ρ < 1/32),
    t.Expansions φ Gₐ C i.length c (coupling i.strength i.ε) ∧
    (p.interior.phiPlane p.lower p.upper p.matrix).StoppedUpper (terminalFace a)
      (expense m (sourceExponent m)) J b ha l Z ∧
    ∀ X, Selected T C (coefficient Gₐ) n (coupling i.strength i.ε) X →
      Ends T C (coefficient Gₐ) n θ (coupling i.strength i.ε) X →
      Nonempty (p.KernelTrial (velocity n θ X) hρ hr (T.D (Tangent.Radii.count n n θ) X))

def EstimatedBefore (a : Gauge W φ m B n) (hβ : β ≤ 1/100)
    (θ C Cₘ J : ℝ) (b : ℕ) {α : ℝ} (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ) :
    Set Args :=
  {z | ∃ (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
    z = (AnchorSite.parameters i (center i c M'),AnchorSite.coordinates Gₐ) ∧
    i.length ∈ Set.Icc n (n+1) ∧
    matrixCube Gₐ (1/128) ∧ (∀ l k, Gₐ l k = Gₐ k l) ∧
    |i.y*Real.sqrt Gₐ.det/i.length - 1| ≤ 1/4 ∧
    (∀ a b, M' a b = M' b a) ∧
    (∀ l k, |M' l k - Gₐ l k| ≤ (n^4)⁻¹) ∧
    |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2 ∧
    StoppedEstimates a hβ θ C J b ha l Z i c Gₐ M'}

/-- The field on a compact physical strip uses no field or directional
regularity hypothesis. The pointwise input is stated on the strip itself. -/
theorem phi_stopped_field (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J α : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ) {Cₘ : ℝ} (hₘ : 0 < Cₘ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (Z : ℕ → ℕ → ℝ)
    (small : ∀ i, Tendsto (Z i) atTop (𝓝 0)) :
    ∀ᶠ C : ℝ in atTop,
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
      ∀ K : Set Args, IsCompact K → K ⊆ EstimatedBefore a hβ θ C Cₘ J b ha l Z →
      let hj := (terminal_spec a hβ).1
      let hs := (terminal_spec a hβ).2
      (∀ f, ContinuousOn (MovingCap.monitor hj hs (((n:ℝ)^d)⁻¹) f) K) ∧
      ∀ D : Finset UnitTorusL2, (∀ f ∈ D, ‖f‖ ≤ E) → MovingCap.FieldOn hj hs D K θ C d := by
  filter_upwards [phi_prior_window W φ m hβ hθ hs hE d hₘ hB d₀ hJ hδ ha l Z small,
    eventually_ge_atTop (0:ℝ)] with C hC hpos
  filter_upwards [hC] with b hb
  let m' := Selection.method hB d₀ b m
  filter_upwards [hb] with B hB'
  filter_upwards [hB',tendsto_natCast_atTop_atTop.eventually (Gauge.account W φ m' B)]
    with n hn hX
  intro a K hK h
  have hh : K ⊆ MovingCap.admissible a ∩ MovingCap.viable a C θ E d := by
    intro z hz
    obtain ⟨i,c,Gₐ,M',rfl,hi,hₐ,hsym,hx,hg,hnear,hm,hu⟩ := h hz
    obtain ⟨p,_,_,_,fit,hy,hw⟩ := hn a i hi Gₐ hₐ hsym hx M' hg hnear c hm
    obtain ⟨point,hpoint,ρ,hρ,hr,hex,hf',hk⟩ := hu p fit hy
    exact ⟨(p.coordinates_physical hₐ hsym rfl 1 1).1,
      i,center i c M',Gₐ,p,hsym,hx,rfl,hw point hpoint hρ hr hex hf' hk⟩
  have hi := hh.trans inter_subset_left
  have hn' := a.pos
  exact ⟨fun f => (MovingCap.monitor_continuous (terminal_spec a hβ).1
      (terminal_spec a hβ).2 (hX a) (σ:=((n:ℝ)^d)⁻¹) (by positivity) f).mono hi,
    fun D hD => MovingCap.field_on (hX a) hpos hK hi (hh.trans inter_subset_right) D hD _ _⟩

#print axioms phi_stopped_field
end Critical.Shield.Prescribed
