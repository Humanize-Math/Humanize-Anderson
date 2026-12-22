import Critical.AnnulusOutput
import Critical.TransitPointPush

/-! Exact velocity recursion downstream of the last perturbed annulus. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPropagateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


theorem joint_step (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j<s.grid.k) :
    ∀ᵐ z ∂ν₀, ∀d:H, π (j+1) d=0 → h.Clean j z →
      h.jointRate π (j+1) z d =
        h.jointRate π j z d + s.update j (h.maskRate j z 0 (h.jointRate π j z d)) ∧
      h.IntegrableOutput j z 0 (h.jointRate π j z d) := by
  have hp : ∀ᵐ z ∂ν₀, h.Observed π hj.le z ∧
      h.Observed π (show j+1 ≤ s.grid.k from hj) z ∧ h.Accurate (j+1) z :=
    (h.observed π hj.le).and ((h.observed π (show j+1 ≤ s.grid.k from hj)).and (h.accurate (j+1)))
  filter_upwards [hp] with z hz
  intro d hd hs
  obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape (j+1)) (h.measured_tape (j+1)) hp
    (h.tape (j+1) z) (h.combined π (j+1) d)
  have h₁ := h.leg hj.le hz.1 (fun n => (ha n).1) ht (h.previous ch)
  have h₂ := h.leg (show j+1 ≤ s.grid.k from hj) hz.2.1 (fun n => (ha n).2.1) ht ch
  have hu := h.auxiliary_limit hz.2.2 (fun n => (ha n).2.2) hd ch
  exact ⟨h₁.next hj h₂ hs hu,h₁.integrable hj hs⟩

variable {Γ I:Type} [MeasurableSpace Γ]

theorem propagates (π : ℕ → H →L[ℝ] RealTorusL2) (b : Tangent.Motion (ℕ→Ω) Γ I H)
    (ρ : Measure Γ) (v : Input) (hw : ∀ᶠ u in 𝓝 w, s.Room u) {i j : ℕ}
    (hj : j ≤ s.grid.k) (hp : ∀ l ∈ Finset.Ico i j, ∀ᵐ z ∂ν₀, π (l+1) (b.average ρ z)=0) :
    Shot.Propagates h v (h.jointResponse π b ρ) i j := by
  intro l hl
  have hl' := (Finset.mem_Ico.mp hl).2
  have hk := hl'.trans_le hj
  filter_upwards [ae_restrict_mem (h.safe_meas hj),ae_restrict_of_ae (hp l hl),
    ae_restrict_of_ae (h.joint_step π hk),ae_restrict_of_ae (h.physical_integrable hw v)]
    with z hz he ha hf
  have hh := h.safe_good hz
  obtain ⟨ha',hu⟩ := ha _ he (hh.2 l hl')
  have hv := hf l hk ⟨hh.1,fun k hkl => hh.2 _ (lt_of_lt_of_le hkl hl')⟩
  unfold Shot.effect Shot.signal jointResponse
  rw [h.maskRate_add hk z v _ _ hv hu]
  exact ha'

end Room
end Gauge
end Critical.Shield.Method.Vary

