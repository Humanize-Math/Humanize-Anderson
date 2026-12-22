import Critical.TangentFourthCells
import Critical.TangentStartRegion
import Critical.TangentFourthFlat

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockMarkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Start (Major)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {E : Set Ω} {n p : ℕ} {X Y : Ω → Op}
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1

open Start (Remote)
variable {ρ : ℝ} {T : Ω → Op}

structure Mark (P : ProbabilityMeasure Ω) (E : Set Ω) (w ρ A : ℝ) (T : Ω → Op) : Prop where
  rate : 0 ≤ ρ
  sparse : ∀ x : UnitTorus, ∃ U : Set Ω, MeasurableSet U ∧ (P : Measure Ω).real U ≤ ρ^2 ∧
    ∀ z ∉ U, ∀ f, Inside f x w → T z f = 0
  localOp : ∀ z, Travels (T z) w
  norm : Major P E 2 (fun z => ‖T z‖) A

theorem Mark.of_charge (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hw : w ≤ R/4)
    (h : Remote P T 256 ρ R) (ht : ∀ z, Travels (T z) w)
    (hm : Major P E 256 (fun z => w^2*‖T z‖) A) (hs : 0 < w) :
    Mark P E w ρ (A/w^2) T := by
  refine ⟨hr,?_,ht,?_⟩
  · intro x
    obtain ⟨U,hu,hc,hv⟩ := h x
    refine ⟨U,hu,hc.trans (pow_le_pow_of_le_one hr hr' (by decide)),?_⟩
    exact fun z hz f hf => hv z hz f (hf.mono hw)
  · rw [div_eq_inv_mul]
    refine ((hm.lower (by decide : 2 ≤ 256)).scale
      (by positivity : 0 ≤ (w^2)⁻¹)).mono le_rfl (.of_forall fun z => ?_)
    rw [inv_mul_cancel_left₀ (by positivity)]

theorem shift_inside (d : I) (hu : Inside u x R) :
    Inside (shift d u) x R := by
  filter_upwards [hu,torusMultiplication_coe (Modulation.phase d) u] with z hz he hf
  rw [shift,he,hz hf,mul_zero]

theorem Mark.left (h : Mark P E w ρ A T) (d : I) :
    Mark P E w ρ A (fun z => shift d*T z) := by
  refine ⟨h.rate,?_,fun z x r f hf => shift_inside d (h.localOp z x r f hf),?_⟩
  · intro x
    obtain ⟨U,hu,hc,hv⟩ := h.sparse x
    refine ⟨U,hu,hc,fun z hz f hf => ?_⟩
    rw [ContinuousLinearMap.mul_apply,hv z hz f hf,map_zero]
  · refine h.norm.mono le_rfl (.of_forall fun z => ?_)
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (shift_norm d))

theorem Mark.next (h : Mark P E w ρ A T) (hw : 0 < w) (hu : w ≤ 1) (d : I) :
    Mark P E w ρ (147*A*(w*cost d)) (act d T) := by
  refine ⟨h.rate,?_,?_,?_⟩
  · intro x
    obtain ⟨U,hm,hc,hv⟩ := h.sparse x
    refine ⟨U,hm,hc,fun z hz f hf => ?_⟩
    rw [act,Modulation.bracket,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,hv z hz _ (shift_inside d hf),hv z hz f hf,map_zero,sub_zero]
  · intro z x r f hf
    have hl := h.localOp z x r _ (shift_inside d hf)
    have hr := shift_inside d (h.localOp z x r _ hf)
    simpa only [neg_one_smul,sub_eq_add_neg,act,Modulation.bracket,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply] using hl.add (hr.smul (-1))
  · have hd := cost_nonneg d
    refine (h.norm.scale (by positivity : 0 ≤ 147*(w*cost d))).mono (le_of_eq (by ring))
      (.of_forall fun z => ?_)
    obtain ⟨b⟩ := Seed.cover hw
    have hc : Modulation.Localized b (T z) ‖T z‖ := by
      intro i f hf
      exact ⟨(h.localOp z _ _ _ hf).mono (by linarith only),(T z).le_opNorm _⟩
    exact ((cell_bracket hc (norm_nonneg _) hw.le d).norm (by positivity) hw hu).trans_eq
      (by ring)

theorem Flat.right (h : Flat w n A M) (d : I) : Flat w n A (M*shift d) := by
  refine ⟨h.pos,?_⟩
  intro ds hd k x v hv
  rw [bracketList_right,ContinuousLinearMap.mul_apply,shift_apply]
  exact h.bound ds hd (d+k) hv

theorem Flat.left (h : Flat w n A M) (hw : 0 ≤ w) (d : I) : Flat w n A (shift d*M) := by
  refine ⟨h.pos,?_⟩
  intro ds hd k x v hv
  have he (f : H) : ⟪shift d f,v⟫_ℂ = ⟪f,shift (-d) v⟫_ℂ := by
    simpa only [neg_neg] using shift_dual (-d) f v
  rw [bracketList_left,ContinuousLinearMap.mul_apply,he]
  refine (h.bound ds hd k (shift_inside (-d) hv)).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (price_nn hw h.pos ds) (sq_nonneg _)))
  exact ((shift (-d)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (shift_norm _))


end Critical.Trajectory.FirstContact.Outer.Block

