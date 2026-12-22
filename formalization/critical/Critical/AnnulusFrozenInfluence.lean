import Critical.AnnulusFrozenObstacle
import Critical.LocalMaskRadius

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenInfluenceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance annulusFrozenInfluenceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenInfluenceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}



variable (π : ℕ → H →L[ℝ] RealTorusL2)
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "rⱼ" => Real.sqrt (s.grid.t (j+1))

theorem muted_noise (hj : j ≤ s.grid.k) (hn : 1 ≤ n₀) :
    ∀ᵐ z ∂ν₀, h.frozenGood j z → ∀ (d : H) (x : UnitTorus) (R : ℝ),
      (∀ k ≤ j, ∀ y, dist y x ≤ R + m.cost s.grid n₀ j → h.bareSpot π k d y = 0) →
      Muted (h.frozenNoise π j z d) x R := by
  induction j with
  | zero =>
    filter_upwards [h.muted_seed π] with z hz
    intro hs d x R hu
    apply hz hs.1 d
    simpa [Method.cost] using hu 0 le_rfl
  | succ j ih =>
    have hj₀ := (Nat.le_succ j).trans hj
    filter_upwards [ih hj₀,h.muted_step π hj hn] with z hz ht
    intro hs d x R hu
    apply ht (hs.2 j (Nat.lt_succ_self j))
    · apply hz ⟨hs.1,fun k hk => hs.2 k (Nat.lt_succ_of_lt hk)⟩
      intro k hk y hy
      apply hu k (Nat.le_succ_of_le hk) y
      rw [m.cost_step,add_comm (m.cost _ _ _),← add_assoc]
      exact hy
    · intro y hy
      apply hu _ le_rfl
      have hc : 0 ≤ m.cost s.grid n₀ j :=
        Finset.sum_nonneg fun i _ =>
          (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr (s.grid.pos (i+1))))
      rw [m.cost_step]
      exact hy.trans (add_le_add_left ((m.reach_large hn
        (Real.sqrt_pos.mpr (s.grid.pos (j+1)))).trans (le_add_of_nonneg_left hc)) R)

/-- Uniform support theorem for all perturbations at once, including
sample-dependent directions constructed after observation of the tape. -/
theorem vector_support (hj : j < s.grid.k) (hn : 1 ≤ n₀) :
    ∀ᵐ z ∂ν₀, h.frozenGood j z → ∀ (d : H) (x : UnitTorus),
      (∀ k ≤ j, ∀ y, dist y x ≤ m.dependency*n₀*rⱼ → h.bareSpot π k d y = 0) →
      h.frozenVectorRate j z 0 (h.frozenNoise π j z d) x = 0 := by
  have hc := m.cost_bound s.grid (zero_lt_one.trans_le hn) j hj
  rw [m.cost_step] at hc
  have hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hr' := (m.room hn hr).2
  filter_upwards [h.muted_noise π hj.le hn] with z hz
  intro hs d x hu
  refine h.muted_vector hj z (hz hs d x _ ?_)
  intro k hk y hy
  exact hu k hk y (hy.trans (by linarith only [hc,hr',hr]))

end Room
end Gauge
end Critical.Shield.Method.Vary
