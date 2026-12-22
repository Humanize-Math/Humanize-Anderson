import Critical.TransitFrozenNoise
import Critical.AnnulusFrozenSilent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenJitterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance annulusFrozenJitterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenJitterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
namespace FrozenLeg



def fresh (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2) (j : ℕ) (d : H) :=
  ((⌊A⌋₊:ℝ)⁻¹ * (Real.sqrt (s.grid.t (j+1)))^2) • (h.combined π (j+1) d (Fin.last (j+1))).val

theorem auxiliary_shift (hz : h.Accurate (j+1) z) (ha : ∀ n, h.Accurate (j+1) (a n))
    (ch : Chord θ (fun n => h.tape (j+1) (a n)) (fun _ => h.tape (j+1) z)
      (h.tape (j+1) z) (h.combined π (j+1) d)) :
    Tendsto (fun n => (θ n)⁻¹ • (auxiliary s j (a n) - auxiliary s j z)) atTop
      (𝓝 (fresh h π j d)) := by
  let i : Fin (j+1+1) := Fin.last (j+1)
  let c := (⌊A⌋₊:ℝ)⁻¹ * (Real.sqrt (s.grid.t (j+1)))^2
  have ht := tendsto_pi_nhds.mp ch.vel i
  have hh := ((h.channels (j+1) i).signal.subtypeL.continuous.tendsto _).comp ht
  have he := hh.const_smul c
  refine he.congr fun n => ?_
  change c • ((θ n)⁻¹ • ((h.tape (j+1) (a n) i).val - (h.tape (j+1) z i).val)) = _
  rw [ha n i,hz i,smul_comm c,smul_sub]
  rfl

theorem point_difference (h : s.Room w) (j : ℕ) (u z : ℕ → Ω) (x : UnitTorus) :
    ‖(h.frozenMask j u - fixed h j u z) x‖ ≤
      jitterRate * ‖(auxiliary s j u - auxiliary s j z) x‖ := by
  let L := switch_exists.choose
  have hl : 0 ≤ L := switch_exists.choose_spec.1.le
  have hs : Switch L := switch_exists.choose_spec.2
  let b := m.d.spread (Real.sqrt_pos.mpr (s.grid.pos (j+1))) (h.frozenOutput j u)
  rw [h.frozenMask_eq,ContinuousMap.sub_apply,Real.norm_eq_abs]
  change |ψ (b x + j₀ (auxiliary s j u x)) - ψ (b x + j₀ (auxiliary s j z x))| ≤ _
  rw [ψ,ψ]
  refine (hs _ _).trans ?_
  rw [sub_sub_sub_cancel_right,← mul_sub,add_sub_add_left_eq_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),ContinuousMap.sub_apply,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (jitter_control.choose_spec.2 _ _) (by norm_num : (0:ℝ) ≤ 2)) hl).trans_eq ?_
  unfold L jitterRate
  ring


include l hj in
theorem local_mask {x : UnitTorus} {R : ℝ} (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (hs : h.FrozenClean j z)
    (hu : Muted D x (R + m.reach ⌊A⌋₊ (Real.sqrt τ)))
    {J : C(UnitTorus, ℝ)} (hJ : ∀ y, dist y x ≤ R+Real.sqrt τ → J y = 0)
    (ht : Tendsto (fun n => (θ n)⁻¹ • (auxiliary s j (a n)-auxiliary s j z)) atTop (𝓝 J)) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ n, 0 ≤ b n ∧
      ∀ y, dist y x ≤ R+Real.sqrt τ →
      |((θ n)⁻¹ • (h.frozenMask j (a n)-h.frozenMask j z)) y| ≤ b n := by
  let F (n : ℕ) := (θ n)⁻¹ • (fixed h j (a n) z - fixed h j z z)
  let G (n : ℕ) := (θ n)⁻¹ • (auxiliary s j (a n) - auxiliary s j z)
  let T := h.frozenRate j z 0 D
  have hf : Tendsto F atTop (𝓝 T) := (l.fixed_chord hj hs).vel
  have hg : Tendsto G atTop (𝓝 J) := ht
  refine ⟨fun n => jitterRate*‖G n-J‖ + ‖F n-T‖,?_,fun n => ⟨?_,?_⟩⟩
  · have hh := ((hg.sub_const J).norm.const_mul jitterRate).add (hf.sub_const T).norm
    simpa only [sub_self,norm_zero,mul_zero,add_zero] using hh
  · have hh := jitter_nonneg
    positivity
  intro y hy
  have h₁ := (G n-J).norm_coe_le_norm y
  rw [ContinuousMap.sub_apply,hJ y hy,sub_zero] at h₁
  have h₂ := (F n-T).norm_coe_le_norm y
  rw [ContinuousMap.sub_apply,show T y = 0 from h.muted_rate hj z hn hu hy,sub_zero] at h₂
  rw [← Real.norm_eq_abs]
  have h₃ : h.frozenMask j z = fixed h j z z := h.frozenMask_eq j z
  rw [h₃,← sub_add_sub_cancel (h.frozenMask j (a n)) (fixed h j (a n) z) (fixed h j z z),
    smul_add,ContinuousMap.add_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ h₂)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ jitter_nonneg)
  unfold G
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,norm_smul,norm_smul,mul_left_comm jitterRate]
  exact mul_le_mul_of_nonneg_left (point_difference h j (a n) z y) (norm_nonneg _)

end FrozenLeg
end Room
end Gauge
end Critical.Shield.Method.Vary
