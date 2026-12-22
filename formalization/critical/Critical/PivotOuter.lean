import Critical.PivotGeometry
import Critical.PivotTests

/-! The terminal radius of the block recursion lies strictly inside
the common capped prefix. The bounds use the actual coupling in
the strip and hence apply also to a one-sided limit at a switch. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotOuterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Gauge
theorem Plate.coupling (h : w ∈ Plate β J A) (hn : 0 < N) (ha : N ≤ A) :
    0 < w.2.1.2.1 ∧ w.2.1.2.1^2 * N ≤ 64 := by
  have hw := ha.trans h.1
  have hl := hn.trans_le hw
  have hs := h.2.2.strength
  have hg := Real.pi_pos.trans_le hs.1
  have hu := pow_le_pow_left₀ hg.le
    (hs.2.trans (by linarith only [Real.pi_le_four] : 2*Real.pi ≤ 8)) 2
  rw [mul_pow,Real.sq_sqrt hl.le] at hu
  exact ⟨pos_of_mul_pos_left hg (Real.sqrt_nonneg _),
    (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans (hu.trans_eq (by norm_num))⟩

theorem outer_order (hpos : 0 < β) (hβ : β ≤ 1/100000000) (hn : 0 < N) (ha : N ≤ A)
    (hl : L ≤ 2*N) : -A/100 < -β*L := by
  have he := mul_le_mul_of_nonneg_left hl hpos.le
  have hu := mul_le_mul_of_nonneg_right hβ hn.le
  linarith only [ha,hn,he,hu]

theorem BeforeShot.through {z : ℝ} (h : s.BeforeShot w y R) (hz : z < y) :
    Through (s.rolling (-w.1) w.2.1) P z R := by
  intro i hi t ht hu
  exact (s.ratio_le w i t _).mp (h i hi t ht (hu.trans_lt hz))

theorem active_cap (s : Gauge W φ m B A) (hc : Covered W φ m B J R N)
    (hn : 0 < N) (hβ : β ≤ 1/100000000) (he : ⌊A⌋₊ = n)
    (ha : A = max N (n:ℝ)) (h : NearSite W φ m B J R N n w) :
    Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) := by
  have hv := (s.before_center hc hn he ha h).filter_mono
    (nhdsWithin_le_nhds (s := stateBox n))
  obtain ⟨u,⟨L,hL⟩,hu⟩ := (h.and_eventually hv).exists
  exact (hu L hL).through (outer_order q.beta hβ hn
    ((le_max_left _ _).trans_eq ha.symm) hL.short)

end Gauge
end Critical.Shield.Method.Vary
