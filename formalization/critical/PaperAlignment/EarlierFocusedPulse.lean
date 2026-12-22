import Critical.TangentThermalJoint
import Critical.LocalUpperWeight
import Critical.TransitEndPulse

/-! Exponentially weighted heat preimages for the normalized decision probes. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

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

namespace Board

private def focusedPrice (v : Pulse) :=
  (‖v.euclidean v.γ‖ / 2)⁻¹ * v.tailConst 1

private theorem earlier_raw_leg (v : Pulse) {w : ℝ} (hw : 0 < w) (hs : w ≤ 1) (hr : w*v.δ < 1/2)
    {τ : ℝ} (hτ : 0 < τ) (ht : τ ≤ v.γ/2*w^2) (y : UnitTorus) :
    LocalLeg hτ (torusTranslationIsometry y (v.raw w)) y w 1 (v.tailConst 1) := by
  let a := v.γ-τ/w^2
  have ha : 0 < a := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr
    (ht.trans_lt (mul_lt_mul_of_pos_right (half_lt_self v.time) (by positivity))))
  let g : Pulse := {v with γ := a, time := ha}
  refine ⟨torusTranslationIsometry y (g.raw w),?_,?_⟩
  · have hh := g.weighted_fixed hw hs zero_lt_one hr y
    rw [Pulse.fixed,map_smul,map_smul,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hh
    have hu := le_of_mul_le_mul_left hh (inv_pos.mpr (g.euclidean_pos g.time.le))
    refine hu.trans ?_
    unfold Pulse.tailConst
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by norm_num)) (by positivity)
    have hga : g.γ ≤ v.γ := sub_le_self _ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hga (by norm_num)) (by positivity)
  have he : τ + g.γ*w^2 = v.γ*w^2 := by
    change τ+a*w^2 = _
    unfold a
    field_simp
  have hrw : torusFourierHeat (L := 1) _
      (add_nonneg hτ.le (mul_pos g.time (sq_pos_of_pos hw)).le) =
      torusFourierHeat (L := 1) _ (mul_pos v.time (sq_pos_of_pos hw)).le := by congr 1
  have hc : torusFourierHeat _ hτ.le (torusTranslationIsometry y (g.raw w)) =
      torusTranslationIsometry y (torusFourierHeat _ hτ.le (g.raw w)) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [torusFourierHeat_repr,Stay.repr_shift,Stay.repr_shift,torusFourierHeat_repr,mul_assoc]
  rw [hc,Pulse.raw,Pulse.raw,dif_pos hw,dif_pos hw,torusFourierHeat_unit_add_apply,hrw]
  rfl

private theorem earlier_focused_single (v : Pulse) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ v.γ/2*w^2 →
      ∀ unit y, LocalLeg hτ (PulseLimit.chosen v unit w y) y w 1 (focusedPrice v) := by
  let c := ‖v.euclidean v.γ‖
  have hc : 0 < c := v.euclidean_pos v.time.le
  have hl : Tendsto (fun w : ℝ => ‖v.raw w‖) (𝓝[>] 0) (𝓝 c) := by
    simpa only [Pulse.torus_raw] using v.norm_limit v.γ
  have hs : ∀ᶠ w : ℝ in 𝓝[>] 0, w*v.δ < 1/2 :=
    (((continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (show (0:ℝ)*v.δ < 1/2 by norm_num))) :
      ∀ᶠ w in 𝓝 (0:ℝ), w*v.δ < 1/2).filter_mono nhdsWithin_le_nhds
  have hsmall : ∀ᶠ w : ℝ in 𝓝[>] 0, w < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,hs,hsmall,hl.eventually
    (lt_mem_nhds (show c/2 < c by linarith))] with w hw hr hsm h τ hτ ht unit y
  have hw' : 0 < w := hw
  let a := if unit then ‖v.raw w‖ else c
  have ha : c/2 ≤ a := by
    unfold a
    split
    · exact le_of_lt h
    · exact half_le_self hc.le
  have hpos := (half_pos hc).trans_le ha
  obtain ⟨f,hf,he⟩ := earlier_raw_leg v hw' hsm.le hr hτ ht y
  refine ⟨((a⁻¹:ℝ):ℂ) • f,?_,?_⟩
  · rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le (half_pos hc) ha)
      hf (norm_nonneg _) (by positivity)
  rw [map_smul,←he,←map_smul]
  cases unit <;> rfl

theorem earlier_focused_preimages (d : Alarm.Family m) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ᶠ w : ℝ in 𝓝[>] 0,
    ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ γ*w^2 →
      ∀ i y, LocalLeg hτ ((m.probes w).p i y) y w 1 C := by
  obtain ⟨unit,hu⟩ := d.identify
  letI : NeZero d.d := d.pos
  let I := Fin (Pulse.size d.d)
  letI : Nonempty I := ⟨⟨0,Pulse.size_pos _⟩⟩
  let v : I → Pulse := Pulse.orbit d.u
  let k := fun i => (v i).γ/2
  let p := fun i => focusedPrice (v i)
  have hn : ∀ i, 0 ≤ p i := fun i => by unfold p focusedPrice Pulse.tailConst; positivity
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image (Finset.univ : Finset I) k Finset.univ_nonempty
  refine ⟨k l,(∑ i, p i)+1,half_pos (v l).time,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => hn i)) zero_lt_one,?_⟩
  have hp := eventually_all.mpr (fun i => earlier_focused_single (v i))
  filter_upwards [hp] with w hw τ hτ ht i y
  obtain ⟨j,hj⟩ := hu w i y
  rw [hj]
  obtain ⟨f,hf,he⟩ := hw j hτ (ht.trans (mul_le_mul_of_nonneg_right
    (hl j (Finset.mem_univ _)) (sq_nonneg _))) unit y
  exact ⟨f,hf.trans ((Finset.single_le_sum (fun i _ => hn i)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_right zero_le_one)),he⟩

#print axioms earlier_focused_preimages
end Board
end Gauge
end Critical.Shield.Method.Vary