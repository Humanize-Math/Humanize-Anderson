import Critical.TransitFrozenShort
import Critical.AnnulusBallRestart

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenOptionsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Shot Shot.Backheat

variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "Op" => UnitTorusOperator
variable {f n : ℕ}
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)

def frozenEarly (j : ℕ) {i : ℕ} (hi : i < s.grid.k) (z : ℕ → Ω) (x : UnitTorus)
    (v : Input) (V : ℕ → Op) (η Z : ℝ) :=
  let T := sandwich (h.frozenFace hi) z v.2.1 (V i)
  Board.area s j i T x + Real.exp (-η*A)*(‖T‖+2*Z)

/-- The early index is chosen before the direction, the size of the
remaining noise, and the bound on intermediate physical velocities.
This makes one choice valid simultaneously for two velocities. -/
theorem frozen_options {k o : ℕ} {η C ε b D κ : ℝ}
    (hj : j < s.grid.k) (hk : j ≤ k) (hf : 1 ≤ f)
    (ht : A^(window)*s.grid.t 0 ≤ τ)
    (he : 0 ≤ ε) (hb : 0 ≤ b) (hp : FrozenWindow s (window) n b K η C ε D κ o) :
    ∃ pick : Fin (2*n+1) → ℕ, ∃ hi : ∀ a, pick a < j,
      (∀ a, A^f*s.grid.t (pick a+1) ≤ τ ∧ τ ≤ A^(window)*s.grid.t (pick a+1)) ∧
      ∀ z : ℕ → Ω, Cloud.CompactPast s.grid (fun r => h.frozenMask r z) k n (window) A →
        ∀ x : UnitTorus, ∃ a : Fin (2*n+1), ∀ (v : Input) (U : Op) (V : ℕ → Op)
          {c Z : ℝ}, 0 ≤ c → h.FrozenFollows z v V (pick a) j →
          (∀ r ∈ Finset.Icc (pick a) j, ‖V r‖ ≤ Z) →
          c * ‖h.frozenVectorRate j z v U x‖ ≤
            A^(raise)*Real.exp (-η*A)*(c*‖kinetic v.2.1‖) +
            A^(raise)*(c*h.frozenEarly j ((hi a).trans hj) z x v V η Z) +
            c*‖h.frozenVectorRate j z 0 (U-V j) x‖ := by
  obtain ⟨pick,hp₀,hm⟩ := h.frozen_warm_pair (J:=n) (d:=f) hj hk ht
  refine ⟨pick,fun i => (hp₀ i).1,fun i => (hp₀ i).2,?_⟩
  intro z hc x
  obtain ⟨a,ha⟩ := hm x z z hc hc
  refine ⟨a,?_⟩
  intro v U V c Z hs hV hZ
  have hh : A*s.grid.t (pick a+1) ≤ τ := (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by linarith only [s.large] : 1 ≤ A) (by omega : f ≠ 0))
    (s.grid.pos (pick a+1)).le).trans (hp₀ a).2.1
  have hu := h.frozen_cascade hj (hp₀ a).1 z v V he hb hp hk hh (hp₀ a).2.2 hc x
    (ha z (.inl rfl)) hV hZ
  refine (mul_le_mul_of_nonneg_left (h.frozen_recent hj z v U (V j) x) hs).trans ?_
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left hu hs).trans_eq ?_) le_rfl
  dsimp only [frozenEarly,Board.area]
  rw [←pow_mul]
  ring

end Room

end Gauge
end Critical.Shield.Method.Vary
