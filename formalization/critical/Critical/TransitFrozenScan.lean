import Critical.TransitFrozenCoupling

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenScanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot Shot.Backheat Tangent
open Lifts (MatrixData)

variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "Op" => UnitTorusOperator
variable {f n : ℕ}
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)

/-- The early trajectory includes all the physical derivatives and just the
noise perturbations generated before the chosen intermediate face. -/
theorem frozen_choices {k o : ℕ} {η C ε b D κ : ℝ}
    (hj : j < s.grid.k) (hk : j ≤ k) (hf : 1 ≤ f)
    (ht : A^(window)*s.grid.t 0 ≤ τ)
    (he : 0 ≤ ε) (hb : 0 ≤ b) (hp : FrozenWindow s (window) n b K η C ε D κ o) :
    ∃ pick : Fin (2*n+1) → ℕ, ∃ hi : ∀ a, pick a < j,
      (∀ a, A^f*s.grid.t (pick a+1) ≤ τ ∧ τ ≤ A^(window)*s.grid.t (pick a+1)) ∧
      ∀ z : ℕ → Ω, Cloud.CompactPast s.grid (fun r => h.frozenMask r z) k n (window) A →
        ∀ x : UnitTorus, ∃ a : Fin (2*n+1),
        ∀ (r : ℝ) (X : Tangent.Match.Velocity MatrixData) (U : Op) (V : ℕ → Op) (Z : ℝ),
          let v := Board.passing w A r X
          let c := Board.scaling w A r X
          let Y := fun l => h.frozenJet v s.surface l z + V l
          h.FrozenFollows z 0 V (pick a) j →
          (∀ l ∈ Finset.Icc (pick a) j, ‖Y l‖ ≤ Z) →
          c * ‖h.frozenVectorRate j z v (h.frozenJet v s.surface j z + U) x‖ ≤
            A^(raise)*Real.exp (-η*A)*‖X.2.2.2‖ +
            A^(raise)*(c*h.frozenEarly j ((hi a).trans hj) z x v Y η Z) +
            c*‖h.frozenVectorRate j z 0 (U-V j) x‖ := by
  obtain ⟨pick,hi,hb',ho⟩ := h.frozen_options hj hk hf ht he hb hp
  refine ⟨pick,hi,hb',?_⟩
  intro z hz x
  obtain ⟨a,ha⟩ := ho z hz x
  refine ⟨a,?_⟩
  intro r X U V Z v c Y hv hy
  have hc : 0 < c := Shot.factor_pos A r w.2.1.2.1 X
  have he := ha v (h.frozenJet v s.surface j z + U) Y hc.le
    (h.frozen_augmented hj.le z v V hv) hy
  have h₀ : c * ‖kinetic v.2.1‖ = ‖X.2.2.2‖ := Board.slope_matrix w A r X
  have h₁ : h.frozenJet v s.surface j z + U - Y j = U - V j :=
    add_sub_add_left_eq_sub _ _ _
  rwa [h₀,h₁] at he

end Room

end Gauge
end Critical.Shield.Method.Vary
