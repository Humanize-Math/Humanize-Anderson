import Critical.TangentSweepSparse
import Critical.TangentSweepGrowth
import Critical.TangentSweepAdvance

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepAmountInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot


open Slice
namespace Room

variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) (v : Input) (V : UnitTorusOperator)
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "ht₀" => stamp_pos s i


variable {k n : ℕ}

theorem sweep_amount {V' : ℕ → UnitTorusOperator} (hw : Wall s K) (hp : SweepSharp s)
    (hr : SweepRate s K) (hk : k ≤ s.grid.k) (hl : i ≤ j) (hj' : j ≤ k)
    (hV : h.Follows z v V' i k) (hs : h.SweepFull k n z) :
    ‖smoothCell (stamp_pos s j) (sandwich (c₀) z v.2.1 (V' j))‖ ≤
      A^(2*n+9) * (sweepResidue m A v (V' i)/t₁+h.sweepMass hi z v (V' i)) := by
  have hh : ∀ l ∈ Finset.Ico i k, ∀ x,
      |h.maskRate l z v (V' i) x| ≤ s.grid.t (l+1)*(responseGain m *
        h.sweepEntry hi z v (V' i) K) := by
    intro l hl x
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hl
    exact h.sweep_sensor (hu.trans_le hk) hi z v (V' i) hw hp hl x
  have hd := responseGain_nonneg m
  have hu := mul_nonneg hd (h.sweepEntry_nonneg hi z v (V' i) K)
  have he := h.sweep_increment hk hV hu hh hs hl hj'
  have hb : 0 ≤ sweepResidue m A v (V' i)/t₁ := by
    have := s.grid.pos (i+1)
    unfold sweepResidue
    positivity
  have hg : 0 ≤ crudePriceStep m k := zero_le_one.trans (crudePriceStep_one m k)
  have hm := q.setup.nonneg
  have hβ := q.beta
  refine (h.sweep_stable hj hi z v (V' i) hw.high hw.leak hl (V' j)).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))).trans ?_)
  exact sweep_multiply hr.large (h.sweepMass_nonneg hi z v (V' i)) hb (by positivity)
    (by positivity) hg (sq_nonneg _) hr.budget (hr.updates _ hk) (hr.step _ hk) hr.response
    hd hr.cap hr.single

end Room
end Gauge
end Critical.Shield.Method.Vary
