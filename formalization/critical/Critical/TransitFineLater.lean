import Critical.TransitFineRoot

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineLaterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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

namespace Room
open Shot Shot.Sparse

variable (h : s.Room w)

def Slots (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)
    (x : ℝ) (j : ℕ) (K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ Slice.stations m K →
    let i := s.grid.firstFace x + n*Slice.width m K A
    i < j → ∀ hi : i < s.grid.k, eLpNorm (h.compressed hi v V) 32
      ((ν₀).restrict (h.safe j)) ≤ ENNReal.ofReal (Slice.thermalBudget β A v)

end Room

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k n : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ

open Shot.Sparse


theorem ticks_later (h : t.Room w) (hw : ∀ᶠ u in 𝓝 w, t.Room u)
    (hk : k ≤ endIndex) (X : TangentV) {K c : ℝ}
    (hc : Slice.Balance t K) (hl : A ≤ -w.1) (hg : ‖w.2.1.2.1‖ ≤ 1)
    (hx : X.1 = 1) (hv : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    (hr : Prefix s t) (p : t.Shot (Real.log (rad k))) (hk' : Real.log (rad k) < -β*A)
    (he : Even.Capped ν₀ 128 (d.current hk hk X) (Real.exp (c*A)))
    (hf : d.FineCurrent hk X) (ha : 40000 ≤ A) (hA : 18*(1+6/b)^2 ≤ A) :
    let v := direction (reverseVelocity (r₀) w.2.1.2.1 X)
    let V := Shot.Sparse.velocity h v (d.follow h hk X)
    h.Slots v V (Real.log (rad k)) j K →
      h.Measured v V (t.grid.firstFace (Real.log (rad k))) j K := by
  intro v V hs
  refine d.compressed_ticks h hw hk X hc hl hg hv ?_
  intro n
  cases n with
  | succ k => exact hs _ (Nat.succ_pos k)
  | zero =>
    intro _
    suffices h0 : ∀ i : ℕ, t.grid.firstFace (Real.log (rad k)) = i →
        i < j → ∀ hu : i < t.grid.k, eLpNorm (h.compressed hu v V) 32
          ((ν₀).restrict (h.safe j)) ≤ ENNReal.ofReal (Slice.thermalBudget b A v) from
      h0 (t.grid.firstFace (Real.log (rad k)) + 0*Slice.width r K A) (by simp)
    rintro i rfl hi' hu'
    have hb := (d.filtered_charge hk hx hv hr h hw p hk' he).operator.measured
    have hh := h.first_tick p v V hu' ha hA hb (d.fine_current hk hx hv hr h hw p hk' hf)
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono (h.heat_safe hi'.le) le_rfl)).trans hh
end Board
end Gauge
end Critical.Shield.Method.Vary
