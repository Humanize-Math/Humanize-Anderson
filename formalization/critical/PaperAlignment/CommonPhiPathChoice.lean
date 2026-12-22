import PaperAlignment.CommonPhiPathTrial

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPathChoiceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonPhiPathChoiceRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiPathChoiceRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]



open Tangent Tangent.Cylindrical.Channel
namespace AnchorSite
variable {i : Cutoff} {θ ρ : ℝ} (p : AnchorSite a i x Gₐ)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))

attribute [local instance] Rotation.meas
variable {p} (u : p.Rotation (terminalFace a))
   (hρ : 0 < ρ) (hr : ρ < 1/32) (X : Bloc)

theorem Rotation.terminal_trial (hx : X.1 = 1)
    (hu : u.size128 p.index p.arc θ hρ hr X ≠ ⊤) :
    Nonempty (p.KernelTrial (Prescribed.velocity n θ X) hρ hr
      (u.size128 p.index p.arc θ hρ hr X).toReal) := by
  refine ⟨⟨u.Γ,u.I,u.ν,u.d,u.b,128,by decide,ENNReal.toReal_nonneg,?_⟩⟩
  rw [ENNReal.ofReal_toReal hu]
  unfold kernelNorm Rotation.size128
  rw [u.response_eq p.index p.arc (θ:=θ) X hx]
  refine iSup_mono fun y => ?_
  simp only [Nat.cast_ofNat]
  exact eLpNorm_mono_measure _ (Measure.restrict_le_self)

def pathTime (n θ : ℝ) (j : ℕ) :=
  if j < Tangent.Radii.count n n θ then -Real.log (Tangent.Radii.radius n n θ j) else n/100

theorem path_endpoint : pathTime n θ (endIndex) = n/100 := by
  unfold pathTime
  rw [if_neg (lt_irrefl _)]

theorem path_time (j : ℕ) :
    -pathTime n θ j = Real.log (rad (min j (endIndex))) := by
  unfold pathTime
  split
  · next hj => rw [neg_neg,min_eq_left hj.le]
  next hj =>
    rw [min_eq_right (not_lt.mp hj),Tangent.Radii.radius,if_neg (lt_irrefl _),Real.log_exp,neg_div]

theorem path_schedule (fit : Tangent.Radii.Fit n n θ) (hβ : β ≤ 1/100) (j : ℕ) :
    a.Shot (-pathTime n θ j) := by
  rw [path_time]
  exact scheduled fit hβ (min_le_right j (endIndex))

end AnchorSite
end Critical.Shield.Prescribed
