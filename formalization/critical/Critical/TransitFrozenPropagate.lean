import Critical.TransitFrozenNoise
import Critical.TransitFrozenCoupling
import Critical.AnnulusFrozenSafe
import Critical.AnnulusSequence
import Critical.TransitPointPush

/-! Differentiation of the frozen-reference decision on physical sample paths. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenPropagateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room

variable (h : s.Room w)
local instance transitFrozenPropagateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance transitFrozenPropagateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


theorem frozen_joint_step (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j<s.grid.k) :
    ∀ᵐ z ∂ν₀, ∀d:H, π (j+1) d=0 → h.FrozenClean j z →
      h.frozenNoise π (j+1) z d =
        h.frozenNoise π j z d + s.update j (h.frozenRate j z 0 (h.frozenNoise π j z d)) := by
  have hp : ∀ᵐ z ∂ν₀, h.FrozenObserved π hj.le z ∧
      h.FrozenObserved π (show j+1 ≤ s.grid.k from hj) z ∧ h.Accurate (j+1) z :=
    (h.frozen_observed π hj.le).and ((h.frozen_observed π (show j+1 ≤ s.grid.k from hj)).and (h.accurate (j+1)))
  filter_upwards [hp] with z hz
  intro d hd hs
  obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape (j+1)) (h.measured_tape (j+1)) hp
    (h.tape (j+1) z) (h.combined π (j+1) d)
  have h₁ := h.frozen_leg hj.le hz.1 (fun n => (ha n).1) ht (h.previous ch)
  have h₂ := h.frozen_leg (show j+1 ≤ s.grid.k from hj) hz.2.1 (fun n => (ha n).2.1) ht ch
  have hu := h.auxiliary_limit hz.2.2 (fun n => (ha n).2.2) hd ch
  exact h₁.next hj h₂ hs hu

variable {Γ I:Type} [MeasurableSpace Γ]

/-- No independence is needed on the inactive steps.  The auxiliary
directions vanish there, so their perturbation evolves by the very same
linearized corrections as an arbitrary bounded potential. -/
theorem frozen_propagates (π : ℕ → H →L[ℝ] RealTorusL2) (b : Tangent.Motion (ℕ→Ω) Γ I H)
    (ρ : Measure Γ) {i j : ℕ} (hj : j ≤ s.grid.k)
    (hp : ∀ l ∈ Finset.Ico i j, ∀ᵐ z ∂ν₀, π (l+1) (b.average ρ z)=0) :
    ∀ᵐ z ∂(ν₀).restrict (h.frozenSafe j),
      h.FrozenFollows z 0 (fun k => h.frozenResponse π b ρ k z) i j := by
  have he : ∀ᵐ z ∂ν₀, ∀ l ∈ Finset.Ico i j, h.FrozenClean l z →
      h.frozenResponse π b ρ (l+1) z = h.frozenResponse π b ρ l z +
        s.update l (h.frozenRate l z 0 (h.frozenResponse π b ρ l z)) := by
    refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun hl => ?_
    have hk := (Finset.mem_Ico.mp hl).2.trans_le hj
    filter_upwards [hp l hl,h.frozen_joint_step π hk] with z hz hs
    exact hs _ hz
  filter_upwards [ae_restrict_mem (h.frozenSafe_meas hj),ae_restrict_of_ae he] with z hz hf
  exact fun l hl => hf l hl ((h.frozenSafe_good hz).2 l (Finset.mem_Ico.mp hl).2)

theorem frozen_combined (π : ℕ → H →L[ℝ] RealTorusL2) (b : Tangent.Motion (ℕ→Ω) Γ I H)
    (ρ : Measure Γ) (v : Input) {i j : ℕ} (hj : j ≤ s.grid.k)
    (hp : ∀ l ∈ Finset.Ico i j, ∀ᵐ z ∂ν₀, π (l+1) (b.average ρ z)=0) :
    ∀ᵐ z ∂(ν₀).restrict (h.frozenSafe j), h.FrozenFollows z v
      (fun k => h.frozenJet v s.surface k z + h.frozenResponse π b ρ k z) i j :=
  (h.frozen_propagates π b ρ hj hp).mono
    fun z hz => h.frozen_augmented hj z v _ hz

end Room

end Gauge
end Critical.Shield.Method.Vary
