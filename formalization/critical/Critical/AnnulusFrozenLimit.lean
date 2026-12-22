import Critical.AnnulusBallClosed
import Critical.AnnulusFrozenVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenLimitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 96000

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


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Room
variable {Y : ℝ} (h : s.Room w)


private theorem frozen_mask_lift {u : ℕ → Input} (g : ∀ i, s.Room (u i))
    {l : ℕ} (hl : l < s.grid.k) {z : ℕ → Ω} (hu : Tendsto u atTop (𝓝 w))
    (hv : Tendsto (fun n => (g n).frozenV l z) atTop (𝓝 (h.frozenV l z))) :
    Tendsto (fun n => (g n).frozenMask l z) atTop (𝓝 (h.frozenMask l z)) := by
  have hc := h.frozen_output_cont hl z g hu hv
  have hd := m.d.spread_chord (Real.sqrt_pos.mpr (s.grid.pos (l+1)))
    (a := fun n => (g n).frozenNode l) (b := fun n => (g n).frozenNode l)
    (c := h.frozenNode l) (θ := fun _ => 1) (D := fun _ => 0) (K := 0)
    (restore W z) (.of_forall fun _ => one_ne_zero) hc hc
    (by intro y; simp) (by simp)
  simp_rw [Room.frozenMask_eq]
  exact (hd.activation (m.input W s.grid ⌊A⌋₊ l (restore W z))).fst

theorem frozenV_limit {u : ℕ → Input} (g : ∀ i, s.Room (u i))
    (ha : s.Account Y) {l : ℕ} (hl : l ≤ s.grid.k) {z : ℕ → Ω}
    (ht : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0)) :
    Tendsto (fun i => (g i).frozenV l z) atTop (𝓝 (h.frozenV l z)) := by
  have hu : Tendsto u atTop (𝓝 w) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (covers_dist ha (g i) h z).trans (le_abs_self _)) ht)
  induction l with
  | zero =>
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => by
        rw [dist_eq_norm]
        exact (covers_field ha (g i) h z).trans (le_abs_self _)) ht)
  | succ l ih =>
    have hv := ih (Nat.le_of_succ_le hl)
    have hm := h.frozen_mask_lift g hl hu hv
    simp_rw [Room.frozen_evolve]
    exact hv.add (((s.update l).continuous.tendsto _).comp hm)

theorem frozen_mask_limit {u : ℕ → Input} (g : ∀ i, s.Room (u i))
    (ha : s.Account Y) {l : ℕ} (hl : l < s.grid.k) {z : ℕ → Ω}
    (ht : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0)) :
    Tendsto (fun i => (g i).frozenMask l z) atTop (𝓝 (h.frozenMask l z)) := by
  exact h.frozen_mask_lift g hl (tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (covers_dist ha (g i) h z).trans (le_abs_self _)) ht))
      (h.frozenV_limit g ha hl.le ht)

end Room
end Gauge
end Critical.Shield.Method.Vary
