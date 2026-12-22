import PaperAlignment.CommonPhiPointTest
import PaperAlignment.CommonPhiSampled

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPathTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonPhiPathTrialRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiPathTrialRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]



open Tangent Tangent.Cylindrical.Channel
namespace AnchorSite
variable {i : Cutoff} {θ ρ : ℝ} (p : AnchorSite a i x Gₐ)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The actual Gaussian rotation supplied at a fixed mesh layer. -/
structure Rotation {i : Cutoff} (p : AnchorSite a i x Gₐ) (j : ℕ) where
  Γ : Type
  I : Type
  [meas : MeasurableSpace Γ]
  ν : ProbabilityMeasure Γ
  d : Channel.Stencil Γ I (j+1) n
  b : Raw.Readings ((p.interior.phiPlane p.lower p.upper p.matrix).channels j) Γ I n

attribute [local instance] Rotation.meas

variable {p} {j : ℕ} (u : p.Rotation j) (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)

/-- Keep all four forward components even for trials with time velocity
different from one. -/
def Rotation.response (θ : ℝ) (X : Bloc) (z : ℕ → Ω) :=
  let r := p.interior.phiPlane p.lower p.upper p.matrix
  let y := (p.interior.allowed.phiView p.matrix hj hs).onSource W
  let V := r.jet j (Method.Vary.forward (Tangent.Radii.radius n n θ 0) x.2.1 X) a.surface ∘ restore W
  let J := Region.compressed y.resolved (r.sheet hj).rate
  y.motion z (Prescribed.velocity n θ X) (V z) + J z ((u.b.motion W u.d).average (u.ν : Measure u.Γ) z)

theorem Rotation.response_eq (X : Bloc) (hx : X.1 = 1) :
    u.response hj hs θ X =
      p.interior.movedInverse p.lower p.upper p.matrix hj hs
        (Prescribed.velocity n θ X) (u.ν : Measure u.Γ) u.d u.b := by
  have he : Method.Vary.forward (rad 0) x.2.1 X =
      Prescribed.direction x (Prescribed.velocity n θ X) := by
    change (-X.1,_,_) = (-1,_,_)
    rw [hx]
    rfl
  unfold response
  rw [he]
  rfl

/-- The original sup over centers and the full L^128 norm. -/
def Rotation.size128 (θ : ℝ) (hρ : 0 < ρ) (hr : ρ < 1/32) (X : Bloc) : ℝ≥0∞ :=
  ⨆ y, eLpNorm (fun z => PointKernel.entry p.matrix s hρ hr
    (u.response hj hs θ X z) y) 128 (P₀)

end AnchorSite
end Critical.Shield.Prescribed
