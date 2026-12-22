import Critical.TangentFlowJumpSlice
import Critical.AnnulusEvenCap

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockFlowJumpBallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.Even
variable {F G : Ω → H}

theorem major_iff_capped {V : Type*} [NormedAddCommGroup V] {T : Ω → V}
    (hE : MeasurableSet E) :
    Major P E n (fun z => ‖T z‖) A ↔ Capped ((μ).restrict E) n T A := by
  constructor
  · rintro ⟨ha,Y,hm,hc,_,hy⟩
    exact ⟨Y,⟨ha,hm.restrict,(eLpNorm_mono_measure _ Measure.restrict_le_self).trans hc⟩,hy⟩
  rintro ⟨Y,hm,hc⟩
  refine ⟨hm.pos,E.indicator (fun z => ‖Y z‖),
    (aestronglyMeasurable_indicator_iff hE).mpr hm.measured.norm,?_,
    Set.indicator_nonneg (fun _ _ => norm_nonneg _),?_⟩
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hE,eLpNorm_norm]
    exact hm.upper
  filter_upwards [hc,ae_restrict_mem hE] with z hz he
  rw [Set.indicator_of_mem he,Real.norm_eq_abs]
  exact hz.trans (le_abs_self _)

theorem PatchBound.scaled {c : ℂ} (hE : MeasurableSet E) (hw : 0 < w)
    (hG : ∀ x, Capped ((μ).restrict E) 8 (fun z => ballNorm x (2*w) (G z)) A)
    (hF : ∀ᵐ z ∂(μ).restrict E, F z = c • G z)
    (hc : ‖c‖ ≤ B*w^2) :
    PatchBound P E w (B*A) F := by
  classical
  have ha := (hG 0).pos
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hc) (by positivity)
  refine ⟨mul_nonneg hb ha,fun x => ?_⟩
  let d (z : Ω) := if F z = c • G z then B*‖ballNorm x (2*w) (G z)‖ else ‖F z‖/w^2
  refine ⟨d,fun z => ?_,?_,?_⟩
  · unfold d
    split <;> positivity
  · have hh := (major_iff_capped (P:=P) hE).mpr (hG x)
    refine (hh.scale hb).mono le_rfl (hF.mono fun z hz => ?_)
    exact (if_pos hz).le
  intro z v hv
  unfold d
  split
  next hz =>
    rw [hz,inner_smul_left,norm_mul,Complex.norm_conj,← inner_conj_symm,Complex.norm_conj]
    have hn : 0 ≤ ballNorm x (2*w) (G z) := norm_nonneg _
    rw [Real.norm_of_nonneg hn]
    exact (mul_le_mul hc (inside_inner hv) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  next =>
    rw [div_mul_cancel₀ _ (by positivity : w^2 ≠ 0)]
    exact norm_inner_le_norm _ _


end Critical.Trajectory.FirstContact.Outer.Block

