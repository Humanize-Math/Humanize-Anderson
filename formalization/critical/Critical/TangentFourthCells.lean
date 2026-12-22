import Critical.ModulationCell
import Critical.ModulationOverlap
import Critical.TangentFourthSparse

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockCellsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {b : Seed.Cover w} {F : Fin b.n → Set Ω} {r : ℝ}

theorem cell_bracket (h : Localized b M A) (ha : 0 ≤ A) (hw : 0 ≤ w) (d : I) :
    Localized b (bracket (shift d) M) (3*A*(w*cost d)) := by
  intro j u hu
  let x := b.center j
  have he : bracket (shift d) M u = M (Modulation.deviation d x u) - Modulation.deviation d x (M u) := by
    simp only [bracket,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
      Modulation.deviation,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_sub,map_smul]
    abel
  rw [he]
  obtain ⟨hl,hm⟩ := h j _ (deviation_inside d hu)
  obtain ⟨hr,hn⟩ := h j u hu
  constructor
  · simpa only [neg_one_smul,sub_eq_add_neg] using
      hl.add ((deviation_inside d hr).smul (-1))
  have hd := cost_nonneg d
  refine (norm_sub_le _ _).trans ((add_le_add (hm.trans (mul_le_mul_of_nonneg_left
    (variation d x hu) ha)) ((variation d x hr).trans
      (mul_le_mul_of_nonneg_left hn (by positivity)))).trans_eq ?_)
  dsimp [x]
  rw [dist_self]
  ring

theorem cell_iter (h : Localized b M A) (ha : 0 ≤ A) (hw : 0 ≤ w) (ds : List I) :
    Localized b (bracketList ds M) (price w (3^ds.length*A) ds) := by
  induction ds generalizing M A with
  | nil => simpa only [bracketList,price_empty,List.length_nil,pow_zero,one_mul]
  | cons d ds ih =>
    rw [bracketList,price_cons,List.length_cons,pow_succ,
      show 3^ds.length*3*A*(w*cost d) = 3^ds.length*(3*A*(w*cost d)) by ring]
    have hd := cost_nonneg d
    exact ih (cell_bracket h ha hw d) (by positivity)

theorem cell_iter_bound (h : Localized b M A) (ha : 0 ≤ A) (hw : 0 < w) (hu : w ≤ 1)
    (hr : w ≤ r) (ds : List I) (hd : ds.length ≤ 4) :
    ‖bracketList ds M‖ ≤ price r (4000*A) ds := by
  have hl := cell_iter h ha hw.le ds
  refine (hl.norm (price_nn hw.le (by positivity) ds) hw hu).trans ?_
  unfold price
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  have h₃ : (3:ℝ)^ds.length ≤ 3^4 := pow_le_pow_right₀ (by norm_num) hd
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (by linarith only [h₃] : 49*(3:ℝ)^ds.length ≤ 4000) ha)
    (pow_le_pow_left₀ hw.le hr _) (by positivity) (by positivity)) (tariff_nonneg _)

theorem cell_action (h : CellAction b F X) (ds : List I) :
    CellAction b F (fun z => bracketList ds (X z)) := by
  induction ds generalizing X with
  | nil => exact h
  | cons d ds ih => exact ih (h.next d)

theorem cell_scattered (h : CellAction b F X) (hw : 0 < w) (hu : w ≤ 1) (hr : 0 ≤ R)
    (hf : ∀ j, MeasurableSet (F j)) (he : ∀ j, (P : Measure Ω).real (F j) ≤ R)
    (hb : ∀ z, Localized b (X z) B) (hB : 0 ≤ B) (ha : 0 ≤ A) (hs : w ≤ r)
    (hc : (4000*B)^2*81*Real.sqrt R ≤ A^2) :
    Scattered P 4 r A X := by
  refine ⟨ha,fun ds hd => (cell_action h ds).sparse hw hu hr hf he
    (fun z => cell_iter_bound (hb z) hB hw hu hs ds hd)
    (price_nn (hw.le.trans hs) ha ds) ?_⟩
  have hh := mul_le_mul_of_nonneg_left hc (sq_nonneg (r^ds.length * tariff ds))
  unfold price
  convert hh using 1 <;> ring


end Critical.Trajectory.FirstContact.Outer.Block

