import Critical.AnnulusFreeCoordinate
import Critical.AnnulusFreeTwinCover
import Critical.AnnulusFreeTwinSample
import Critical.AnnulusFreeTwinLoss
import Critical.AnnulusFreeGradientPanel



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularTwinSignalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularTwinSignalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularTwinSignalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))



local notation "u₀" => Real.exp (-((historyExponent m+62)*A))

local notation "Q₀" => allowance N θ
/-- Bounds for a single spatial test, allowing both integration over
a cell and evaluation at a point of its translated kernel. -/
structure TraceFees (t : UnitTorus) (g κ : ℝ)
    (G : C₁ → (ℕ → Ω) → (D₀) →L[ℝ] ℝ) : Prop where
  positive : 0 < κ
  small : decayPrice (div_pos positive (by norm_num : (0:ℝ)<128)) ≤ N
  measured : ∀ i, StronglyMeasurable (G i)
  bound : ∀ i z, ‖G i z‖ ≤ M₀
  regular : ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ D₁ ∧
    (∀ i, ∀ᵐ z ∂ν₀, z ∉ S → ‖G i z‖ ≤ (K₀)/8*g/2) ∧
    (∀ i, ∀ᵐ z ∂ν₀, z ∉ S → ∀ k (u : D₀),
      (∀ a, Supported (u a) (closedBall (tile t k) ((σ₁)/16))) →
      |G i z (u - beams (endLevel+1) (tile t i) ((σ₁)/4) u)| ≤ sector t i N g κ k * ‖u‖) ∧
    ∀ i, ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile t i) ((σ₁)/4))).le,
      z.1 ∉ S → z.2 ∉ S → ∀ u,
        let a := beams (endLevel+1) (tile t i) ((σ₁)/4) u
        |G i z.1 a - G i z.2 a| ≤ g/N^10 * ‖a‖

variable {d} {κ Y : ℝ}

theorem TraceFees.twin [NeZero (ord)] (hj : j < endIndex)
    {G : C₁ → (ℕ → Ω) → (D₀) →L[ℝ] ℝ}
    {t : UnitTorus} (h : TraceFees (s:=s) (j:=j) (N:=N) (θ:=θ) (M:=M) t g κ G)
    (hq : Shortage N θ M)
    (hu : θ ≤ 1) (hl : 100 ≤ Real.log N) (hg : 0 < g) (ht : g ≤ 1)
    (hc : Clearance N θ (c₁) (ord) (L₁))
    (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ Q₀)
    (hd₀ : g/4 ≤ |d.rowDen hj|) (hR : 0 ≤ ((load₀).D j X + reserve N H/2)) (hi : d.Genuine hj X H t)
    {H₁ : Set (ℕ → Ω)} (hH : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hy : Even.Bound (ν₀) 256 (fun z => d.stepDirection hj X z t) (Real.exp (36*A)*H))
    (i : C₁) :
    eLpNorm (fun z => G i z (d.stepDirection hj X z t) -
      Response.focused ν₀ (OffBall.regions W) H₁ t (σ₁) ((K₀)/8*g) G i z (d.stepDirection hj X z t)) 128 (ν₀) ≤
      ENNReal.ofReal (2*(g/N^10)*((Q₀)^6*((N^θ)⁻¹*(((load₀).D j X + reserve N H/2))/g)) +
        2*(M₀)*(2*(u₀)+(u₀))*(Real.exp (36*A)*H)) := by
  obtain ⟨S,hS,hd,hz,hf,hpair⟩ := h.regular
  have hn := zero_lt_one.trans_le hq.large
  have hc' := zero_lt_one.trans_le hq.low
  have ha := hq.large.trans d.fit.low
  have hu' := cap_small hq hu
  have hl' : 1 ≤ Real.log N := by linarith
  have hv : (σ₁) ≤ (FreeSum.depth N (c₁):ℝ)/(ord:ℝ) :=
    (le_mul_of_one_le_left hc.width.le (show (1:ℝ) ≤ 2 by norm_num)).trans hc.distance
  have hl₀ : 1 ≤ Q₀ := le_trans (by norm_num : (1:ℝ) ≤ 4096) hc.large
  obtain ⟨V,hv₁,hv₂⟩ := cover_sensor (G:=G i) (d.slice_order hj) (d.rowDen hj) i hi.unit hc.width.le
    (d.beams_basis hj t hl') (d.beams_primitive hj X t hl') h.positive hq.large hg
    h.small (hf i)
    ((aperture_card hv).trans hk) hl₀ (d.beams_budget hj t hl' hi hc hg hR hd₀)
  have he' : (fun z => d.stepDirection hj X z t) = whirl (d.slice_order hj)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X)*d.rowValue hj X t i z) (d.rowNoise hj t) (d.rowBasis hj t)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X) • d.rowGradient hj X t i z) (d.rowDen hj) :=
    funext fun z => (whirl_scale _ _ _ _ _ _ _ z).symm
  have hm : (K₀)/8*g ≤ M₀ := by
    refine le_trans (mul_le_of_le_one_right (by positivity) ht) ?_
    have hp := historyExponent_nonneg m
    have hu'' := mul_nonneg hp (zero_le_one.trans ha)
    refine le_trans ?_ (Real.add_one_le_exp ((historyExponent m+18)*A))
    linarith only [hu',d.fit.low,ha,hu'']
  have hs : (ν₀).real S ≤ (u₀)^256 := by
    rw [←Real.exp_nat_mul]
    exact hd.trans_eq (by push_cast; congr 1;ring)
  have hi' : Integrable (G i) (ν₀) := Integrable.mono' (integrable_const (M₀))
    (h.measured i).aestronglyMeasurable (Filter.Eventually.of_forall (h.bound i))
  refine twin_price (r:=OffBall.regions W) (x:=tile t i) (R:=(σ₁)/4)
    (OffBall.rawInfo W _).le hi' hS hH (by positivity)
    hm (show 0 ≤ g/N^10 by positivity) (h.bound i)
    (hz i) (hpair i) (by positivity) hs hy hv₁ ?_
  filter_upwards [hv₂] with z h'
  simp only [←he'] at h'
  exact h'

end Board
end Gauge
end Critical.Shield.Method.Vary
