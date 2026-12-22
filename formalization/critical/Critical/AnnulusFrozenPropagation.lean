import Critical.AnnulusFrozenJitter
import Critical.AnnulusFrozenClipped
import Critical.TransitFrozenPropagate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenPropagationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance annulusFrozenPropagationSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenPropagationBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
namespace FrozenLeg



include l hj in
theorem muted_next {V : Operator} (r : h.FrozenLeg (j+1) z θ a V)
    {x : UnitTorus} {R : ℝ} (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (hs : h.FrozenClean j z)
    (hu : Muted D x (R + m.reach ⌊A⌋₊ (Real.sqrt τ)))
    {J : C(UnitTorus, ℝ)} (hJ : ∀ y, dist y x ≤ R+Real.sqrt τ → J y = 0)
    (ht : Tendsto (fun n => (θ n)⁻¹ • (auxiliary s j (a n)-auxiliary s j z)) atTop (𝓝 J)) :
    Muted V x R := by
  obtain ⟨b,hb,hb'⟩ := l.local_mask hj hn hs hu hJ ht
  intro f hf
  let F : UnitTorusL2 := f
  let Q (n : ℕ) := (θ n)⁻¹ • (h.frozenMask j (a n)-h.frozenMask j z)
  have he : Tendsto (fun n => ⟪s.update j (Q n) F,F⟫_ℂ) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hl := ((hb.const_mul (Shot.priceAt s j)).mul_const ‖F‖).mul_const ‖F‖
    rw [mul_zero,zero_mul,zero_mul] at hl
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl
    filter_upwards with n
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (update_near s j (Q n) hf (hb' n).1 (hb' n).2) (norm_nonneg _))
  have hv := (l.slope F F).add he
  have hw : 0 ≤ m.reach (⌊A⌋₊:ℝ) (Real.sqrt τ) :=
    (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr (s.grid.pos (j+1))))
  have hd : ⟪D F,F⟫_ℂ = 0 := (hu.shrink (x:=x) (r:=R) (by simpa using hw)) f hf
  rw [hd,zero_add] at hv
  refine tendsto_nhds_unique (r.slope F F) (hv.congr fun n => ?_)
  dsimp only
  rw [h.frozen_evolve j (a n),h.frozen_evolve j z,add_sub_add_comm,smul_add,
    ContinuousLinearMap.add_apply,inner_add_left]
  simp only [Q,Function.comp_apply,map_smul,map_sub,Nat.add_sub_cancel]

end FrozenLeg
end Room
end Gauge
end Critical.Shield.Method.Vary
