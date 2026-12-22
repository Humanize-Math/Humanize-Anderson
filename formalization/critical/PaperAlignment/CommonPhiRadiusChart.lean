import PaperAlignment.CommonPhiRadiusDirection
import PaperAlignment.CommonPhiDelayedStrip

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiRadiusChartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonPhiRadiusChartRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiRadiusChartRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400
variable [StandardBorelSpace Ω] [Nonempty Ω]

local notation "Args" => (ℝ × State) × MatrixData

/-- The compact strip is cut out by the peak cap, the bound on xₐ and
the separation of the two matrices. Uniform control of the listed
microscopic estimates is only required inside that cut. -/
theorem phi_costly_chart (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J α : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ) {Cₘ : ℝ} (hₘ : 0 < Cₘ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) {A x₀ : ℝ} (hA : 0 < A) (hx : 0 < x₀) (hx' : x₀ ≤ 1/3)
    (obs : Delayed.CostlyObservations W φ m A x₀ Cₘ J ha l hB d₀) :
    ∀ᶠ C : ℝ in atTop,
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
      ∀ K : Set Args, IsCompact K → K ⊆ MovingCap.admissible a →
      let S := K ∩ MovingCap.physical a A x₀
      S ⊆ MovingCap.strip n Cₘ →
      (∀ z ∈ S, ∀ hp : 0 < z.1.1, MeasuredExpansion a hβ θ C (MovingCap.decode z hp)
        z.1.2.1 (G (0,0,z.2)) (G (MovingCap.trueState z))) →
      let hj := (terminal_spec a hβ).1
      let hs := (terminal_spec a hβ).2
      IsCompact S ∧ (∃ η > 0, Metric.cthickening η S ⊆ MovingCap.expanded a A x₀) ∧
      (∀ f, ContinuousOn (MovingCap.monitor hj hs (((n:ℝ)^d)⁻¹) f) S) ∧
      ∀ D : Finset UnitTorusL2, (∀ f ∈ D, ‖f‖ ≤ E) → MovingCap.FieldOn hj hs D S θ C d := by
  filter_upwards [phi_costly_direction W φ m hβ hθ hs hE d hₘ hB d₀ hJ hδ ha l hx' obs,
    eventually_ge_atTop (0:ℝ)] with C hC hpos
  filter_upwards [hC] with b hb
  let m' := Selection.method hB d₀ b m
  filter_upwards [hb] with B hB'
  filter_upwards [hB',phi_moving_strip W φ m' B,
    tendsto_natCast_atTop_atTop.eventually (Gauge.account W φ m' B)] with n hn hN hX
  intro a K hK hi S hcut hu
  obtain ⟨hS,_,he⟩ := (hN a).2 A hA x₀ hx K hK hi
  have hh : S ⊆ MovingCap.viable a C θ E d := by
    intro z hz
    have hp := a.pos.trans_le (hcut hz).1.1
    have hl := hu z hz hp
    obtain ⟨hL,hₐ,hsym,hg,hm,_⟩ := MovingCap.decoded_site (hi hz.1) hz.2 (hcut hz) hp
    have heq := (MovingCap.decoded (hi hz.1) hp).2.2
    let i := MovingCap.decode z hp
    let c := z.1.2.1
    let Gₐ := G (0,0,z.2)
    let M' := G (MovingCap.trueState z)
    have hz' : (AnchorSite.parameters i (center i c M'),AnchorSite.coordinates Gₐ) ∈
        MovingCap.physical a A x₀ := by
      have hh : z = (AnchorSite.parameters i (center i c M'),AnchorSite.coordinates Gₐ) := heq
      rw [←hh]
      exact hz.2
    obtain ⟨hy,_⟩ := MovingCap.physical_guards hx' hsym hg hz'
    obtain ⟨p,_,_,_,hw⟩ := hn a i c Gₐ M' ⟨hL,hₐ,hsym,hg,hm,hz'⟩
    rw [heq]
    exact ⟨i,center i c M',Gₐ,p,hsym,hy,rfl,hw hl⟩
  have had : S ⊆ MovingCap.admissible a := inter_subset_left.trans hi
  have hn' := a.pos
  exact ⟨hS,he,fun f => (MovingCap.monitor_continuous (terminal_spec a hβ).1
      (terminal_spec a hβ).2 (hX a) (σ:=((n:ℝ)^d)⁻¹) (by positivity) f).mono had,
    fun D hD => MovingCap.field_on (hX a) hpos hS had hh D hD _ _⟩

end Critical.Shield.Prescribed
