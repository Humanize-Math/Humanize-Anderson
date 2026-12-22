import PaperAlignment.CommonPhiPathChoice

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPathScheduleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonPhiPathScheduleRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiPathScheduleRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]



open Tangent Tangent.Cylindrical.Channel
namespace AnchorSite
variable {i : Cutoff} {θ ρ : ℝ} (p : AnchorSite a i x Gₐ)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The selected family is evaluated before the next change at each
mesh boundary, with the same four scaled coordinates throughout. -/
def Rotations (θ : ℝ) :=
  ∀ j : ℕ, Bloc → p.Rotation (a.grid.firstFace (-pathTime n θ j))

variable {p} (fit : Tangent.Radii.Fit n n θ) (hβ : β ≤ 1/100)
  (hρ : 0 < ρ) (hr : ρ < 1/32) (R : p.Rotations θ)

def inLayer (j : ℕ) (X : Bloc) : ℝ≥0∞ :=
  let ht := path_schedule (a:=a) fit hβ j
  (R j X).size128 ht.bound ht.arc θ hρ hr X

def FiniteSchedule : Prop :=
  ∀ j ≤ endIndex, ∀ X, inLayer fit hβ hρ hr R j X ≠ ⊤

def measuredD (j : ℕ) (X : Bloc) : ℝ :=
  (inLayer fit hβ hρ hr R (min j (endIndex)) X).toReal

theorem measuredD_nonneg (j : ℕ) (X : Bloc) : 0 ≤ measuredD fit hβ hρ hr R j X :=
  ENNReal.toReal_nonneg

theorem measuredD_exact (h : FiniteSchedule fit hβ hρ hr R)
    {j : ℕ} (hj : j ≤ endIndex) (X : Bloc) :
    ENNReal.ofReal (measuredD fit hβ hρ hr R j X) = inLayer fit hβ hρ hr R j X := by
  rw [measuredD,min_eq_left hj,ENNReal.ofReal_toReal (h j hj X)]

private theorem endpoint_trial {s : ℝ} (he : s = n/100) (hc : a.Shot (-s))
    (u : p.Rotation (a.grid.firstFace (-s))) (X : Bloc) (hx : X.1 = 1)
    (hu : u.size128 hc.bound hc.arc θ hρ hr X ≠ ⊤) :
    Nonempty (p.KernelTrial (Prescribed.velocity n θ X) hρ hr
      (u.size128 hc.bound hc.arc θ hρ hr X).toReal) := by
  subst s
  exact Rotation.terminal_trial u hρ hr X hx hu

theorem schedule_trial (h : FiniteSchedule fit hβ hρ hr R) (X : Bloc) (hx : X.1 = 1) :
    Nonempty (p.KernelTrial (Prescribed.velocity n θ X) hρ hr
      (measuredD fit hβ hρ hr R (endIndex) X)) := by
  rw [measuredD,min_self]
  exact endpoint_trial (p:=p) (θ:=θ) hρ hr path_endpoint
    (path_schedule fit hβ (endIndex)) (R (endIndex) X) X hx (h _ le_rfl _)

end AnchorSite
end Critical.Shield.Prescribed
