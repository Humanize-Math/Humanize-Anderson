import PaperAlignment.EarlierRate

/-! A one-sample bound holds at every test center from the common sensor data.
No agreement of the resampling is needed at that center. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedSingleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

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
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {h} {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}

theorem Panel.earlier_single (p : h.Panel hj z M C F)
    (hp : RateProbes s K) (ha : PairDifferential ψ 2 G)
    (hd : ProbeDifferential m (K^2/(δ₀)) L)
    (v : Input) (D : Op) (hU : 0 ≤ U) (x : UnitTorus)
    (hu : ∀ y, dist y x ≤ r₁ → ∀ l, let f := (m.probes (r₁)).p l y
      |h.earlierRow hj z v D f| ≤ U) :
    ‖h.maskRate j z v D x‖ ≤ G*L*(U+earlierFormFee s j v D*F) := by
  let Y := U+earlierFormFee s j v D*F
  have hY : 0 ≤ Y := add_nonneg hU (mul_nonneg (earlierFormFee_nn s j v D) p.nonneg)
  have he (y) (hy : dist y x ≤ r₁) : ‖h.frozenVectorRate j z v D y‖ ≤ Y := by
    rw [pi_norm_le_iff_of_nonneg hY]
    intro l
    rw [Real.norm_eq_abs]
    have h₀ := abs_le.mp (p.earlier_signed y l v D)
    have h₁ := abs_le.mp (hu y hy l)
    rw [abs_le]
    unfold Y
    constructor <;> linarith only [h₀,h₁]
  obtain ⟨_,hg⟩ := h.earlier_spread_rate_pair (z:=z) (z':=z) hj hp hd v v D D
    (le_refl 0) (le_refl 0) hY x (by intros;simp) (by intros;simp) he
  rw [h.rate_sensor hj,mul_assoc]
  exact ((fderiv ℝ ψ (h.drive j z x)).le_of_opNorm_le
    (ha.bound _ (h.drive_bound j z x)) (m.d.spread (Real.sqrt_pos.mpr (s.grid.pos (j+1))) (h.frozenOutputRate j z v D) x)).trans
    (mul_le_mul_of_nonneg_left hg (zero_le_one.trans ha.positive))

end Room
end Gauge
end Critical.Shield.Method.Vary