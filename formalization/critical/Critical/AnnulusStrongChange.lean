import Critical.AnnulusActiveChord

/-! A true noise variation, including the fresh slot, has a derivative
in the range of the bounded insertion map on each safe level. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularStrongChangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}



theorem variable_auxiliary (hz : h.Accurate (j+1) z) (ha : ∀ n, h.Accurate (j+1) (a n))
    (ch : Chord θ (fun n => h.tape (j+1) (a n)) (fun _ => h.tape (j+1) z)
      (h.tape (j+1) z) (h.combined π (j+1) d)) :
    ∃ r, Chord θ (fun n => auxiliary s j (a n)) (fun _ => auxiliary s j z)
      (auxiliary s j z) r := by
  let i : Fin (j+1+1) := Fin.last (j+1)
  let c := (⌊A⌋₊:ℝ)⁻¹ * (Real.sqrt (s.grid.t (j+1)))^2
  let φ := (h.channels (j+1) i).signal.subtypeL
  have ht := ((φ.continuous.tendsto _).comp (tendsto_pi_nhds.mp ch.vel i)).const_smul c
  have hh := ((φ.continuous.tendsto _).comp (tendsto_pi_nhds.mp ch.fst i)).const_smul c
  refine ⟨_,ch.ne,?_,tendsto_const_nhds,ht.congr fun n => ?_⟩
  · have he : c • φ (h.tape (j+1) z i) = auxiliary s j z := by
      change c • (h.tape (j+1) z i).val = _
      rw [hz i]
      rfl
    rw [← he]
    refine hh.congr fun n => ?_
    change c • (h.tape (j+1) (a n) i).val = _
    rw [ha n i]
    rfl
  · change c • ((θ n)⁻¹ • ((h.tape (j+1) (a n) i).val - (h.tape (j+1) z i).val)) = _
    rw [ha n i,hz i,smul_comm c,smul_sub]
    rfl

namespace Leg
variable {h} (l : h.Leg j z θ a D) (hj : j < s.grid.k)

private def tested (h : s.Room w) (j : ℕ) (u : ℕ → Ω) : Choice Unit where
  F _ := h.output j u
  measurable := ((h.node j).measurable.comp measurable_prodMk_left).comp measurable_snd
  range _ := (h.node j).range _

include l hj in
theorem moving_chord (hs : h.Clean j z)
    (hu : ∃ r, Chord θ (fun n => auxiliary s j (a n)) (fun _ => auxiliary s j z)
      (auxiliary s j z) r) :
    ∃ r, Tendsto (fun n => (θ n)⁻¹ • (h.mask j (a n)-h.mask j z)) atTop (𝓝 r) := by
  obtain ⟨C,_,hc⟩ := l.output_bound hj
  have hf : ∀ x, Tendsto (fun n => h.output j (a n) x) atTop (𝓝 (h.output j z x)) := by
    intro x
    have he := l.small.abs.mul_const C
    rw [abs_zero,zero_mul] at he
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hc,he.eventually (gt_mem_nhds hε)] with n hn he'
    rw [Real.dist_eq]
    exact (hn x).trans_lt he'
  have hd := m.d.spread_chord (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
    (a := fun n => tested h j (a n)) (b := fun _ => tested h j z) (c := tested h j z)
    () l.ne hf (fun _ => tendsto_const_nhds) (l.output_vel hj hs) hc
  obtain ⟨r,hr⟩ := hu
  obtain ⟨t,ht⟩ := hd.active hr
  refine ⟨t,ht.vel.congr fun n => ?_⟩
  rw [h.mask_eq j (a n),h.mask_eq j z]
  rfl

include l hj in
theorem change {V : Operator} (r : h.Leg (j+1) z θ a V) (hs : h.Clean j z)
    (hu : ∃ r, Chord θ (fun n => auxiliary s j (a n)) (fun _ => auxiliary s j z)
      (auxiliary s j z) r) :
    ∃ q, V = D + s.update j q := by
  obtain ⟨t,ht⟩ := l.moving_chord hj hs hu
  refine ⟨t,?_⟩
  have hh := ((s.update j).continuous.tendsto _).comp ht
  apply r.slope.unique
  intro x y
  have hc : Continuous (fun A : Operator => ⟪A x,y⟫_ℂ) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  have hv := (l.slope x y).add ((hc.tendsto _).comp hh)
  rw [ContinuousLinearMap.add_apply,inner_add_left]
  refine hv.congr fun n => ?_
  dsimp only
  rw [h.evolve j (a n),h.evolve j z,add_sub_add_comm,smul_add,
    ContinuousLinearMap.add_apply,inner_add_left]
  simp only [Function.comp_apply,map_smul,map_sub,Nat.add_sub_cancel]

end Leg
end Room
end Gauge
end Critical.Shield.Method.Vary

