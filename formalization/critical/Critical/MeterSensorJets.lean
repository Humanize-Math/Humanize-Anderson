import Critical.MeterSensorPhysical
import Critical.TransitFrozenCoarse

/-! Equality of the physical and frozen tangent recursions on the complete mesh.
The operator-valued factor and its Gaussian variation use the same choice
predicate, so the resulting responses agree at every tape. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterSensorJetsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 780000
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
open RollingNoise.Six
variable (h : s.Room w)

theorem frozenSafe_eq (hj : j ≤ s.grid.k) : h.frozenSafe j = h.safe j := by
  ext z
  simp only [frozenSafe,safe,mem_compl_iff,mem_union,mem_iUnion,mem_preimage,
    Function.comp_apply,h.failed_iff,h.frozenFailed_iff]
  have hi : ∀ l ∈ Finset.range j, (∃ x, h.frozenFailure l (restore W z) x) ↔
      (∃ x, h.failure l (restore W z) x) :=
    fun l hl => exists_congr fun x => (h.failure_sensor ((Finset.mem_range.mp hl).trans_le hj) _ x).symm
  exact not_congr (or_congr Iff.rfl (exists_congr fun l => exists_congr fun hl => hi l hl))

theorem frozenVelocity_eq (hj : j ≤ s.grid.k) (v : Input) (z : ℕ → Ω)
    (D : UnitTorusOperator) : h.frozenVelocity v z D j = h.velocity v z D j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [frozenVelocity,velocity]
    rw [ih (Nat.le_of_succ_le hj),h.rate_sensor hj]

theorem frozenJet_eq (hj : j ≤ s.grid.k) (v : Input)
    (Z : (ℕ → Ω) → Scales A) (z : ℕ → Ω) : h.frozenJet v Z j z = h.jet v Z j z :=
  h.frozenVelocity_eq hj v z (h.initialJet v Z z)

theorem frozenV_eq (hj : j ≤ s.grid.k) : h.frozenV j = s.potentialAt j w := by
  funext z
  rw [h.potential,h.stage_eq hj]
  rfl

private theorem samePick {X : Type} {p q : X → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x)
    (he : p = q) : hp.choose = hq.choose := by
  subst q
  rfl

local instance meterSensorJetsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance meterSensorJetsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem frozenNoise_eq {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (π : ℕ → H →L[ℝ] RealTorusL2) (l : ℕ) (z : ℕ → Ω) :
    h.frozenNoise π l z = h.jointRate π l z := by
  by_cases hl : l ≤ s.grid.k
  · rw [frozenNoise,jointRate,dif_pos hl,dif_pos hl]
    let T := {V : h.Tape l → Operator // LipschitzWith (motionBudget s) V}
    let der (v : T) := (((h.shifts_tape l).variation v.2).some.D (h.tape l z)).comp
      (h.combined π l)
    let L : T := ⟨(h.frozenV_factor hl).choose,(h.frozenV_factor hl).choose_spec.1⟩
    let R : T := ⟨(h.potential_factor hl).choose,(h.potential_factor hl).choose_spec.1⟩
    suffices he : L = R from congrArg der he
    apply Subtype.ext
    apply samePick (h.frozenV_factor hl) (h.potential_factor hl)
    rw [h.frozenV_eq hl]
  · rw [frozenNoise,jointRate,dif_neg hl,dif_neg hl]

theorem RawMotion.frozen_eq [StandardBorelSpace Ω] [Nonempty Ω]
    {Γ I : Type} [MeasurableSpace Γ] {r : s.Room w} (d : r.RawMotion j Γ I) :
    d.frozen = d.response := by
  funext l z
  unfold RawMotion.frozen RawMotion.response frozenResponse jointResponse
  rw [r.frozenNoise_eq]

end Room

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M) {k : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match

theorem frozenMotion_eq (hk : k ≤ endIndex) (X : TangentV) :
    d.frozenMotion hk X = (d.motion hk X).response :=
  (d.motion hk X).frozen_eq

theorem frozenMotion_eq_U (hk : k ≤ endIndex) (X : TangentV) (hx : X.1 = 1)
    (hu : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A)) :
    d.frozenMotion hk X = d.U hk X :=
  (d.frozenMotion_eq hk X).trans (d.U_eq hk X hx hu).symm

end Board
end Gauge
end Critical.Shield.Method.Vary
