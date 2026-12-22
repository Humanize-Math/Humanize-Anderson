import Critical.TangentColumnHeat
import Critical.AnnulusPointBudget

/-! Restore the final column from an earlier heat estimate and intervening insertions. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open RealAxis.HeatSymbol
open Tangent Tangent.Cubic.Warm Tangent.Even
open scoped FixedMass NNReal InnerProductSpace
local instance tangentColumnRestoreInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a b : Contact Z δ) (z : Z)
local notation "I" => Grid 4
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

variable {t y : ℝ} {μ : Measure Z} {k : I} {B C D : ℝ}
open Tangent.Reading

theorem wash_restarted (he : a.b.ref.D = b.b.ref.D) (hs : a.a = b.a)
    (hy : a.S = radiusTime y) (ht : b.S = radiusTime t) (h : b.S ≤ a.S)
    (hc : shortAt a k / shortAt b k ≤ C)
    (hu : Capped μ 2 (fun z => wash t (planeColumnResidual b z k)) (b.S*B))
    (hv : Capped μ 2 (fun z => (a.b.V z-b.b.V z) (b.G z (e k))) D) :
    Capped μ 2 (fun z => wash y (planeColumnResidual a z k)) (C*(a.S*(B + (4*B+D)/δ))) := by
  have hd := a.pos
  have ha := a.positive
  have hb := b.positive
  have hp := div_pos (short_pos a k) (short_pos b k)
  have hc' := hp.le.trans hc
  have hB := nonneg_of_mul_nonneg_right hu.pos hb
  have hh : Capped μ 2 (fun z => wash y (planeColumnResidual b z k)) (a.S*B) :=
    (hu.major (.of_forall fun z => wash_drop ((ht.ge.trans h).trans hy.le) _)).mono
      (mul_le_mul_of_nonneg_right h hB)
  have hf : Capped μ 2 (fun z => b.a.L b.s (planeColumnResidual b z k) -
      a.a.L a.s (planeColumnResidual b z k)) (4*B) := by
    refine (hu.weighted (by positivity : 0 ≤ 4/b.S)
      (.of_forall fun z => wash_exchange a b ht h (planeColumnResidual b z k))).mono ?_
    rw [← mul_assoc,div_mul_cancel₀ _ hb.ne']
  have hg := (hf.sub hv (by decide)).weighted (show 0 ≤ a.S/δ by positivity)
    (g := fun z => wash y (a.G z (b.a.L b.s (planeColumnResidual b z k) -
      a.a.L a.s (planeColumnResidual b z k) - (a.b.V z-b.b.V z) (b.G z (e k)))))
    (.of_forall fun z => (wash_norm y _).trans (((a.G z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (a.solve z).choose_spec.2 (norm_nonneg _))))
  refine ((hh.add hg (by decide)).weighted hc' ?_).mono (le_of_eq (by ring))
  filter_upwards with z
  rw [column_restart a b z he hs]
  simp only [wash,map_smul,map_add,norm_smul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

theorem wash_column (h : a.S ≤ 1) (hu : Capped μ 2
    (fun z => wash y (planeColumnResidual a z k)) (B*a.S)) :
    Capped μ 2 (fun z => wash y (ordinaryColumn a z k)) (4*B/a.S) := by
  have hs := a.positive
  have hb := a.base_pos
  have hp := nonneg_of_mul_nonneg_left hu.pos hs
  have h₀ := base_lower a h
  refine (hu.weighted (by positivity : 0 ≤ (a.base^2)⁻¹) ?_).mono ?_
  · filter_upwards with z
    rw [error_as_jet]
    simp only [wash,map_smul,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),le_refl]
  rw [inv_mul_le_iff₀ (by positivity : 0 < a.base^2),← mul_div_assoc,le_div_iff₀ hs]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs.le h₀ 2) hp).trans_eq (by ring))

end Critical.Shield.Method.Vary.Gauge.Shot
