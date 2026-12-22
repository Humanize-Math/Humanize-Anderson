import Critical.AnnulusRateLocal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRateStepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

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
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "n₀" => (⌊A⌋₊:ℝ)

variable (z : ℕ → Ω) (V : ℕ → Op) {g U : ℝ}

def amplitudeNorm (j : ℕ) (x : UnitTorus) :=
  |h.maskRate j z 0 (V j) x|/s.grid.t (j+1)

def activationReach (m : Method q.setup) (A : ℝ) := m.C*A+2

theorem activationReach_nonneg (m : Method q.setup) (hA : 0 ≤ A) : 0 ≤ activationReach m A :=
  add_nonneg (mul_nonneg m.size.le hA) (by norm_num)

def stageGain (s : Gauge W φ m B A) (K : ℝ) :=
  cellGain m K * (s.grid.k:ℝ) * q.setup.M

theorem stageGain_nn (s : Gauge W φ m B A) (K : ℝ) : 0 ≤ stageGain s K :=
  mul_nonneg (mul_nonneg (cellGain_nonneg _ _) (Nat.cast_nonneg _)) q.setup.nonneg

theorem stationary_step (hj : j < s.grid.k) (hz : h.Follows z 0 V 0 j)
    (hg : ‖V 0‖ ≤ g) (hp : ∀ y i, ‖(m.probes (Real.sqrt τ)).p i y‖ ≤ K)
    (hu : 0 ≤ U) (x : UnitTorus)
    (hh : ∀ l < j, ∀ u, dist u x ≤ activationReach m A * Real.sqrt τ → h.mask l z u ≠ 0 →
      h.amplitudeNorm z V l u ≤ U) :
    h.amplitudeNorm z V j x ≤ cellGain m K*g + stageGain s K*U := by
  let L := (s.grid.k:ℝ)*(q.setup.M*U)
  have hl : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg q.setup.nonneg hu)
  have hc : ‖V 0‖ + L ≤ g + L := add_le_add hg le_rfl
  have hn := (norm_nonneg _).trans hg
  rw [show cellGain m K*g + stageGain s K*U = cellGain m K*(g+L) by unfold L stageGain;ring]
  refine h.stationary_mask hj z (V j) x (add_nonneg hn hl) hp ?_
  intro y hy f hf
  let R := m.C*(n₀)*Real.sqrt τ
  let H₁ (l : ℕ) := U*s.grid.t (l+1)
  have hm : h.ActiveMajor z 0 V y R 0 j H₁ := by
    intro l hl'
    have hₗ := (Finset.mem_Ico.mp hl').2
    have ht := s.grid.pos (l+1)
    refine ⟨mul_nonneg hu ht.le,fun u hd hne => ?_⟩
    unfold H₁
    rw [← div_le_iff₀ ht]
    apply hh l hₗ u _ hne
    have hr := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hₗ.le) hj)
    have hD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le s.pos.le)
      m.size.le) (Real.sqrt_nonneg (τ))
    refine (dist_triangle u y x).trans ?_
    unfold R at hd
    unfold activationReach
    linarith only [hd,hy,hD,hr,Real.sqrt_nonneg (s.grid.t (l+1))]
  have he : payment s 0 j H₁ ≤ L := by
    refine le_trans (Finset.sum_le_sum (s := Finset.Ico 0 j)
      (g := fun _ => q.setup.M*U) fun l _ => ?_) ?_
    · unfold priceAt H₁
      have := s.grid.pos (l+1)
      exact le_of_eq (by field_simp; ring)
    · rw [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (mul_nonneg q.setup.nonneg hu)
  have hs := h.mask_patch z 0 V hm hf
  rw [← h.charges z 0 V hz (Nat.zero_le _) le_rfl] at hs
  have hr := norm_add_le ((V j-V 0) (f:H)) (V 0 (f:H))
  rw [ContinuousLinearMap.sub_apply,sub_add_cancel] at hr
  rw [ContinuousLinearMap.sub_apply] at hs
  refine hr.trans ((add_le_add hs ((V 0).le_opNorm _)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by rw [add_comm]; exact (add_le_add le_rfl he).trans hc)
    (norm_nonneg _)

end Room
end Gauge
end Critical.Shield.Method.Vary
