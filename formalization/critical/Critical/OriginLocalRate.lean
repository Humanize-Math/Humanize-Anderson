import Critical.OriginLocalDrive
import Critical.OriginTapes

/-! The derivative of the sum of earlier insertions is the limit
of measurable observables of the local tape sequence on supported
vectors, almost surely on the regular part of the sample space. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orLocalRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input}



theorem Room.play_current (h : s.Room w) (j : ℕ) (z : ℕ → Ω) :
    (h.play j j).V (m.restoredTape W φ h.data.i s.grid j z) = s.potentialAt j w z := by
  rw [h.potential]
  cases j with
  | zero => rfl
  | succ k =>
    exact m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 (k+1) (restore W z) k (Nat.le_succ k) (fun _ => true)

theorem Room.play_bottom (h : s.Room w) (j : ℕ) (z : ℕ → Ω) :
    (h.play j 0).V (m.restoredTape W φ h.data.i s.grid j z) = s.potentialAt 0 w z := by
  rw [h.potential]
  rfl

namespace Drive
variable (d : Drive s w v)

theorem change_eq (j : ℕ) (z : ℕ → Ω) (n : ℕ) :
    d.change j (d.trace j z) n =
      (d.step n)⁻¹ • (s.potentialAt j (w+d.step n • v) z-s.potentialAt j w z) -
      (d.step n)⁻¹ • (s.potentialAt 0 (w+d.step n • v) z-s.potentialAt 0 w z) := by
  rw [← (d.along n).play_current j z,← d.home.play_current j z,
    ← (d.along n).play_bottom j z,← d.home.play_bottom j z]
  rfl

theorem limit (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂(ν₀).restrict (d.home.safe j),
      Tendsto (d.change j (d.trace j z)) atTop (𝓝 (d.home.earlierJet j v z)) := by
  have hh : ∀ᵐ z ∂(ν₀).restrict (d.home.safe j), d.home.good j z :=
    (ae_restrict_mem (d.home.safe_meas hj)).mono fun _ hz => d.home.safe_good hz
  have ht := path_differential v hw s.surface_coupled hj hh _ d.tends
  have hs := initial_differential v hw s.surface_coupled (hh.mono fun _ hz => hz.1) _ d.tends
  filter_upwards [ht,hs] with z h₁ h₂
  have he : d.home.earlierJet j v z =
      d.home.jet v s.surface j z - d.home.initialJet v s.surface z := by
    change _ = _ - d.home.jet v s.surface 0 z
    rw [d.home.split_derivative j,d.home.split_derivative 0]
    simp only [Room.earlierJet,Finset.range_zero,Finset.sum_empty]
    abel
  rw [he]
  refine (h₁.sub h₂).congr (fun n => ?_)
  exact (d.change_eq j z n).symm

open Alarm.OffBall.Collar

theorem change_local (hA : 1 ≤ (⌊A⌋₊:ℝ)) {T : ℝ} {x : UnitTorus}
    {a b : ℕ → Tape j} (h : ∀ n, matchOn j (a n) (b n) x (T + m.cost s.grid ⌊A⌋₊ j))
    {f : H} (hf : Inside f x T) (n : ℕ) :
    d.change j a n f = d.change j b n f := by
  have hh {l : ℕ} {u : Input} (p : s.Room u) (k : ℕ) (hk : k ≤ j) :
      (p.play j k).V (a l) f = (p.play j k).V (b l) f := by
    refine m.interior_action p.data.i s.grid B p.data.c p.data.kinetic p.symbol
      s.rolling_good.2.1.1 j hA k ?_ f hf
    have hc : m.cost s.grid ⌊A⌋₊ k ≤ m.cost s.grid ⌊A⌋₊ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun _ _ _ =>
        (Real.sqrt_nonneg _).trans (m.reach_large hA (Real.sqrt_pos.mpr (s.grid.pos _))))
    exact (h l).shrink (by rw [dist_self,zero_add];gcongr)
  simp only [change,shifted,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    hh (d.along n) j le_rfl,hh d.home j le_rfl,
    hh (d.along n) 0 (Nat.zero_le _),hh d.home 0 (Nat.zero_le _)]

end Drive
end Gauge
end Critical.Shield.Method.Vary
