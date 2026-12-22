import PaperAlignment.EarlierPoint
import PaperAlignment.EarlierBoxes

/-! A physical contact at every radius in a block and the scale
bounds needed to apply the transfer estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal


variable {Z y : ℝ} {z : ℕ → Ω}
local notation "n₀" => (⌊A⌋₊:ℝ)

include d in
theorem shot_between (hk : k < endIndex) (hl : rad k ≤ Real.exp y)
    (hu : Real.exp y ≤ rad (k+1)) :
    s.Shot y ∧ ind k ≤ s.grid.firstFace y ∧ s.grid.firstFace y ≤ ind (k+1) := by
  let l := s.scheduled d.fit d.small hk.le
  let u := s.scheduled d.fit d.small hk
  have h₁ := (Real.log_le_iff_le_exp (d.fit.pos hk.le)).mpr hl
  have h₂ := (Real.le_log_iff_exp_le (d.fit.pos hk)).mpr hu
  have ha := (s.grid.logPoint_mono (Nat.zero_le _)).trans (l.arc.1.trans h₁)
  have hb : y ≤ s.grid.logPoint s.grid.k := (h₂.trans u.arc.2).trans
    (s.grid.logPoint_mono (d.restart_level_open hk))
  obtain ⟨hl',hu'⟩ := s.grid.first_spec ha hb
  exact ⟨⟨hl',hu'⟩,s.grid.first_le (h₁.trans hu'.2),s.grid.first_le (h₂.trans u.arc.2)⟩

theorem point_ratios (hi : i ≤ endIndex) (e : s.Shot y)
    (hA : 10 ≤ A) (hZ : 30 ≤ Z)
    (hl : Real.exp y/(n₀)^n ≤ rad i) (hu : rad i ≤ Real.exp y/(n₀)^Z) :
    4*(d.site hi).S ≤ (d.point e).S ∧
    (d.point e).S/(d.site hi).S ≤ A^(n*2) := by
  have ha := (scale_floor hA).1
  have hn := zero_lt_one.trans ha
  have hi' := d.fit.pos hi
  rw [d.site_time,d.point_time]
  constructor
  · have hh : 2 ≤ (n₀)^Z := by
      have hh : 2 ≤ (n₀) := by linarith only [hA,Nat.lt_floor_add_one A]
      exact hh.trans ((Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le ha.le (by linarith only [hZ])))
    have h := (le_div_iff₀' (by positivity)).mp hu
    have hh' := (mul_le_mul_of_nonneg_right hh hi'.le).trans h
    simpa only [mul_pow,show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (by positivity) hh' 2
  · rw [←div_pow,pow_mul]
    have h := (div_le_iff₀' (by positivity)).mp hl
    have hh := (div_le_iff₀ hi').mpr h
    exact pow_le_pow_left₀ (by positivity)
      (hh.trans (pow_le_pow_left₀ hn.le (Nat.floor_le s.pos.le) _)) _

theorem point_vacant (hi : i ≤ endIndex) (hu : Real.exp y ≤ rad (k+1))
    (hf : s.grid.firstFace y ≤ ind (k+1)) {x : UnitTorus}
    (h : (h₀).Vacant z x (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) :
    (h₀).Vacant z x (A^2*Real.exp y) (2*((d.site hi).S/16)) (ind i) (s.grid.firstFace y) := by
  rw [d.site_time]
  intro l hl ht a ha
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hl
  exact h l (Finset.mem_Ico.mpr ⟨h₁,h₂.trans_le hf⟩)
    (by linarith only [ht,sq_nonneg (rad i)]) a
    (ha.trans (add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) le_rfl))

end Board
end Gauge
end Critical.Shield.Method.Vary