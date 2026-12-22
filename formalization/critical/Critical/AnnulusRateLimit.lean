import Critical.AnnulusRateBand

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRateLimitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem stationary_limit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hp : m.Profiles) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ d : ℕ, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {k : ℕ}
      (h : s.Room w) (z : ℕ → Ω) (V : ℕ → Op), k ≤ s.grid.k → h.Follows z 0 V 0 k →
      Cloud.CompactPast s.grid (fun l => h.mask l z) k n d A →
      ∀ j < k, ∀ x, h.amplitudeNorm z V j x ≤ Real.exp (η*A)*‖V 0‖ := by
  obtain ⟨b,K,hb,hp⟩ := hp
  let c := η/2/q.setup.loss.K
  have hc : 0 < c := div_pos (half_pos hη) q.setup.loss.pos
  have hu := Real.one_lt_exp_iff.mpr hc
  obtain ⟨D',hd⟩ := pow_unbounded_of_one_lt (1+q.setup.g) hu
  let J := 2*(n+1)
  let L := cellGain m K*q.setup.loss.K*q.setup.M
  let M := (n+1:ℝ)*(m.C+2)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (J:ℝ) (η/2) (half_pos hη)).eventually (ge_mem_nhds zero_lt_one)
  refine ⟨J*D',?_⟩
  filter_upwards [Method.meshes hp q.setup,he,eventually_ge_atTop (1:ℝ),eventually_ge_atTop M,
    eventually_ge_atTop (1+cellGain m K+L)] with A hp he hA hM hL
  intro s w k h z V hk hz hs j hj x
  have hP : RateProbes s K := by
    intro l hl y i
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hp s.grid l hl y i)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hl).trans_eq (one_pow _).symm⟩
  have ha : ((n:ℝ)+1)*activationReach m A ≤ A^2+1 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hM s.pos.le).trans (by nlinarith : A*A ≤ A^2+1))
    unfold M activationReach
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hA] : m.C*A+2 ≤ (m.C+2)*A) (by positivity)
  have h₀ := cellGain_nonneg m K
  have h₁ : 1 + cellGain m K + stageGain s K ≤ A^2 := by
    have hg : stageGain s K ≤ L*A :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.grid.count h₀)
        q.setup.nonneg).trans_eq (by unfold L;ring)
    have ht := mul_le_mul_of_nonneg_right hL s.pos.le
    linarith only [hg,ht,hA,mul_le_mul_of_nonneg_left hA h₀]
  have hw := h.stationary_band z V hk hz le_rfl hP hs ha
    (by linarith only [h₁,h₀]) (by linarith only [h₁]) hd.le hu.le j hj x
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have he' : A^J ≤ Real.exp (η/2*A) := by
    rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
      one_mul] at he
    exact he
  refine (mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ (Real.exp c)^j)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have ht := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (hj.le.trans hk)).trans s.grid.count) hc.le
  have he'' : q.setup.loss.K*A*c = η/2*A := by
    have := q.setup.loss.pos
    unfold c
    field_simp
    ring
  rw [he''] at ht
  linarith only [ht]

end Room
end Gauge
end Critical.Shield.Method.Vary
