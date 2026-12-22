import PaperAlignment.EarlierFocusedBoxes
import PaperAlignment.EarlierJointPoint

/-! Any probe whose mask can be active in the enlarged observation ball lies
above the empty band and inherits the same earlier vacancy. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedLiveUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {y u : ℝ} {a x : UnitTorus} {z : ℕ → Ω}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "jt" => s.grid.t (j+1)

theorem earlier_focus_band {J₀ : ℝ} (hi : i ≤ endIndex)
    (hj : j ∈ Finset.Ico (ind i) (ind (k+1))) (hA : 10 ≤ A)
    (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(n₀)^2)
    (hv : (h₀).Vacant z x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (ha : dist a x ≤ A^3*Real.exp y) (h : (h₀).mask j z a ≠ 0) :
    (d.site hi).S ≤ jt ∧ (d.site hi).S ≤ J₀*(jt) := by
  have hn := s.rolling_good.2.1.1
  have ha₀ : 0 ≤ A := s.pos.le
  have ht := s.grid.pos (j+1)
  have he : 100*rad i^2 ≤ (jt)/(n₀)^2 := by
    by_contra! hsmall
    apply h
    refine hv j hj hsmall a (ha.trans ((mul_le_mul
      (pow_le_pow_right₀ (by linarith only [hA] : 1 ≤ A) (by decide : 3 ≤ 4))
        hu (Real.exp_pos _).le (by positivity)).trans (le_add_of_nonneg_right (by positivity))))
  have hr : rad i^2 ≤ (jt)/(n₀)^2 :=
    (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 100)).trans he
  rw [d.site_time]
  constructor
  · exact hr.trans (div_le_self ht.le (one_le_pow₀ (scale_floor hA).1.le))
  refine hr.trans ((div_le_iff₀ (sq_pos_of_pos hn)).mpr ?_)
  rw [mul_right_comm]
  exact le_mul_of_one_le_left ht.le hJ

theorem earlier_focus_vacant (hi : i ≤ endIndex) (hj : j < ind (k+1))
    (hA : 10 ≤ A) (hu : Real.exp y ≤ rad (k+1))
    (hr : Real.sqrt (jt) ≤ Real.exp y)
    (hv : (h₀).Vacant z x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (ha : dist a x ≤ A^3*Real.exp y) :
    (h₀).Vacant z a (A^2*Real.sqrt (jt)) (2*((d.site hi).S/16)) (ind i) j := by
  intro l hl ht b hb
  obtain ⟨hl,hl'⟩ := Finset.mem_Ico.mp hl
  have he : 2*((d.site hi).S/16) ≤ 100*rad i^2 := by
    rw [d.site_time]
    linarith only [sq_nonneg (rad i)]
  refine hv l (Finset.mem_Ico.mpr ⟨hl,hl'.trans hj⟩) (ht.trans_le he) b ?_
  have hm : A^2+A^3 ≤ A^4 := by
    have hh := pow_le_pow_right₀ (by linarith : 1 ≤ A) (by decide : (2:ℕ) ≤ 3)
    have h₁ := mul_le_mul_of_nonneg_right hA (pow_nonneg s.pos.le 3)
    linarith only [hh,h₁,pow_nonneg s.pos.le 3]
  have h₂ := mul_le_mul hm hu (Real.exp_pos y).le (by positivity)
  rw [add_mul] at h₂
  linarith only [dist_triangle b a x,hb,ha,h₂,mul_le_mul_of_nonneg_left hr (sq_nonneg A)]

end Board
end Gauge
end Critical.Shield.Method.Vary