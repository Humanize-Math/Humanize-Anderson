import Critical.SpatialFourthJitter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthNoiseStepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialFourthNoiseStepSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthNoiseStepBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


namespace FrozenLeg
include l in
private theorem tending {K c : ℝ} {a' : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, |a' n - c| ≤ |θ n| * K) : Tendsto a' atTop (𝓝 c) := by
  have he := l.small.abs.mul_const K
  rw [abs_zero,zero_mul] at he
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hh,he.eventually (gt_mem_nhds hε)] with n hn he'
  rw [Real.dist_eq]
  exact hn.trans_lt he'


private def pointChoice (h : s.Room w) (j : ℕ) (u : ℕ → Ω) : Choice Unit where
  F _ := h.frozenOutput j u
  measurable := ((h.frozenNode j).measurable.comp measurable_prodMk_left).comp measurable_snd
  range _ := (h.frozenNode j).range _

include l hj in
theorem paired_chord (hs : h.FrozenClean j z) {J : C(UnitTorus,ℝ)}
    (hu : Tendsto (fun n => (θ n)⁻¹ • (auxiliary s j (a n)-auxiliary s j z)) atTop (𝓝 J)) :
    Chord θ (fun n => h.frozenMask j (a n)) (fun _ => h.frozenMask j z)
      (h.frozenMask j z) (h.frozenRate j z 0 D+h.jitterImpulse j z J) := by
  obtain ⟨C,_,hc⟩ := l.output_bound hj
  have hf : ∀ x, Tendsto (fun n => h.frozenOutput j (a n) x) atTop (𝓝 (h.frozenOutput j z x)) :=
    fun x => l.tending (K:=C) (hc.mono fun _ hn => hn x)
  have hd := m.d.spread_chord (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
    (a := fun n => pointChoice h j (a n)) (b := fun _ => pointChoice h j z) (c := pointChoice h j z)
    () l.ne hf (fun _ => tendsto_const_nhds) (l.output_vel hj hs) hc

  have hh : Chord θ (fun n => auxiliary s j (a n)) (fun _ => auxiliary s j z)
      (auxiliary s j z) J := by
    refine ⟨l.ne,?_,tendsto_const_nhds,hu⟩
    have hh := (l.small.smul hu).add (tendsto_const_nhds (x:=auxiliary s j z))
    rw [zero_smul,zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [l.ne] with n hn
    rw [smul_inv_smul₀ hn]
    exact sub_add_cancel _ _
  simp only [h.frozenMask_eq]
  exact hd.active_pair hh

include l hj in
theorem evolving {J : C(UnitTorus,ℝ)} {V : Operator} (r : h.FrozenLeg (j+1) z θ a V) (hs : h.FrozenClean j z)
    (hu : Tendsto (fun n => (θ n)⁻¹ • (auxiliary s j (a n) - auxiliary s j z)) atTop (𝓝 J)) :
    V = D + s.update j (h.frozenRate j z 0 D + h.jitterImpulse j z J) := by
  have hh := ((s.update j).continuous.tendsto _).comp (l.paired_chord hj hs hu).vel
  apply r.slope.unique
  intro x y
  have hc : Continuous (fun A : Operator => ⟪A x,y⟫_ℂ) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  have hv := (l.slope x y).add ((hc.tendsto _).comp hh)
  rw [ContinuousLinearMap.add_apply,inner_add_left]
  refine hv.congr fun n => ?_
  dsimp only
  rw [h.frozen_evolve j (a n),h.frozen_evolve j z,add_sub_add_comm,smul_add,
    ContinuousLinearMap.add_apply,inner_add_left]
  simp only [Function.comp_apply,map_smul,map_sub,Nat.add_sub_cancel]


end FrozenLeg

end Room
end Gauge
end Critical.Shield.Method.Vary
