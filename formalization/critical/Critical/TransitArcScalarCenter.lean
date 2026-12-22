import Critical.TransitArcScalarMeanRoute

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}


private theorem conj_avg {X : Ω → ℂ} (h : ∀ᵐ z ∂μ, conj (X z) = X z) :
    conj (avg μ X) = avg μ X := by
  rw [avg,← integral_conj]
  exact integral_congr_ae h

private theorem conj_pair {X Y : Ω → ℂ} (h : ∀ᵐ z ∂μ, conj (X z) = X z)
    (g : ∀ᵐ z ∂μ, conj (Y z) = Y z) : conj (pair μ X Y) = pair μ X Y := by
  have he : ∀ᵐ z ∂μ, conj ((X*Y) z) = (X*Y) z := by
    filter_upwards [h,g] with z hz hz'
    rw [Pi.mul_apply,map_mul,hz,hz']
  rw [pair,map_sub,map_mul,conj_avg h,conj_avg g,conj_avg he]

theorem scalar_center (hs : 0 < σ)
    (hv : ∀ᵐ z ∂μ, conj ((V 0 0).value z) = (V 0 0).value z)
    (ht : ∀ᵐ z ∂μ, conj ((V 0 0).tangent z) = (V 0 0).tangent z) :
    line μ V 0 0 = central (base μ V) (mark μ V σ) σ := by
  have h₀ : conj (Feed.plain μ V 0 0) = Feed.plain μ V 0 0 := conj_pair hv hv
  have h₁ : conj (Feed.marked μ V 0 0) = Feed.marked μ V 0 0 := by
    rw [Feed.marked,d2,map_add,conj_pair ht hv,conj_pair hv ht]
  apply Prod.ext
  · exact (Complex.conj_eq_iff_re.mp h₀).symm
  change Feed.marked μ V 0 0 = (σ:ℂ)*((mark μ V σ):ℂ)
  rw [mark,Complex.ofReal_div,Complex.conj_eq_iff_re.mp h₁,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]


theorem center_magnitude (hs : 0 < σ) (h : line μ V 0 0 = central (base μ V) (mark μ V σ) σ) :
    ‖Feed.marked μ V 0 0‖ = σ*|mark μ V σ| := by
  have he : Feed.marked μ V 0 0 = (σ:ℂ)*((mark μ V σ):ℂ) := congrArg Prod.snd h
  rw [he,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hs.le,Real.norm_eq_abs]

end Critical.Tangent.Cubic.Feed.Scalar


namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarCenterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}

open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)

local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)

open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)



variable {h} {e : State} {f d₀ : ℝ}
local notation "endTime" => -β*M


open Cubic.Feed.Scalar (line central base mark scalar_center)
open scoped ComplexConjugate

include hw in
theorem scalar_exact (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) (hs : 0 < σ) :
    let V := h.records s₀ X j y
    line law₀ V 0 0 = central (Cubic.Feed.Scalar.base law₀ V) (Cubic.Feed.Scalar.mark law₀ V σ) σ := by
  intro V
  apply scalar_center hs
  · have hs := (h.contact hj hy).field_symmetric
    refine .of_forall fun z => ?_
    have he := (h.contact hj hy).arc_field z
    rw [show -(h.contact hj hy).s = y from neg_neg _] at he
    change conj ⟪torusOperatorMode 1 (0:Grid 4),
      arcPotential (h.contact hj hy).a (h.contact hj hy).b y z (torusOperatorMode 1 (0:Grid 4))⟫_ℂ = _
    rw [he,inner_conj_symm,hs z,← he]
    rfl
  have hs := (ae_restrict_iff' (h.safe_meas hj)).mp
    (h.tangent_symm hw hj (forward s₀ x.2.1 X))
  filter_upwards [hs] with z hz
  change conj (Cubic.marked _ _ _ (Cubic.tested _ _ _ _ _ _ z) 0 0) =
    Cubic.marked _ _ _ (Cubic.tested _ _ _ _ _ _ z) 0 0
  rw [Cubic.marked,Cubic.tested]
  by_cases he : z ∈ h.safe j
  · simp only [Set.indicator_of_mem he]
    rw [inner_conj_symm,Cubic.drive,inner_neg_right,inner_neg_left,
      inner_add_left,inner_add_right,hz he,Cubic.gradient_symmetric]
  simp [Set.indicator_of_not_mem he]


end Room
end Gauge
end Critical.Shield.Method.Vary
