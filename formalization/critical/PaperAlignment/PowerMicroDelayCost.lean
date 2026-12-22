import PaperAlignment.PowerMicroDelay

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open Board

theorem historyCharge_mono {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (m : Method q.setup)
    (hj : j ≤ k) : historyCharge m C D j ≤ historyCharge m C D k := by
  have hm := q.setup.nonneg
  have ha := amplification_nonneg m
  have hn := jitter_nonneg
  unfold historyCharge
  exact mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right ha) hj)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)))
    (by positivity) (by positivity)

theorem early_stability (m : Method q.setup) (φ : UnitTorusMollifier) (B : ℝ)
    {κ C D : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ (δ a : ℝ) (K : ℕ), 0 < δ ∧ 0 < a ∧ ∀ {A : ℝ} {s : Gauge W φ m B A} {j : ℕ},
      j < s.grid.k → κ*Real.sqrt (s.grid.t (j+1)) < s.buffer →
      j ≤ K ∧ δ*Real.sqrt (s.grid.t (j+1)) ≤ a*Real.sqrt s.startTime ∧
        s.grid.t (j+1)*(historyCharge m C D j*a^2/s.startTime) < gateWidth m := by
  obtain ⟨L,K,hL,hk⟩ := early_steps (W:=W) m φ B hκ
  let G := L^2*historyCharge m C D K
  have ht : Tendsto (fun a : ℝ => G*a^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((continuous_const.mul (continuous_id.pow 2) :
      Continuous (fun a : ℝ => G*a^2)).continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  obtain ⟨a,ha,h₀⟩ := ((ht.eventually (gt_mem_nhds (gateWidth_pos m))).and
    self_mem_nhdsWithin).exists
  have h₁ : 0 < a := h₀
  refine ⟨a/L,a,K,by positivity,h₁,?_⟩
  intro A s j hj he
  obtain ⟨hj',hr⟩ := hk hj he
  refine ⟨hj',?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ a/L)).trans_eq (by field_simp; ring)
  have hs := (Real.sqrt_le_iff.mp hr).2
  rw [mul_pow,Real.sq_sqrt s.startTime_pos.le] at hs
  have hm := q.setup.nonneg
  have hn := jitter_nonneg
  have hA := amplification_nonneg m
  have ht' := s.startTime_pos
  have hu : 0 ≤ historyCharge m C D j := by unfold historyCharge; positivity
  calc
    _ ≤ L^2*s.startTime * (historyCharge m C D K*a^2/s.startTime) :=
      mul_le_mul hs (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (historyCharge_mono hC hD m hj') (sq_nonneg _)) ht'.le) (by positivity) (by positivity)
    _ = G*a^2 := by unfold G; field_simp; ring
    _ < _ := ha

end Critical.Shield.Method.Vary.Gauge.Room
end
