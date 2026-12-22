import Critical.TangentFourthExpense

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockEdgeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return.Difference.Fourth (iter cost_le)

theorem Rows.integrated (hw : 0 ≤ w) (h : Rows P Set.univ 2 4 w A X)
    (hi : ∀ k, IntegrableOn (fun z => entry (X z) 1 k) E μ)
    (ds : List I) (hd : ds.length ≤ 4) (k : I) :
    |iter ds (fun j => ∫ z in E, entry (X z) 1 j ∂μ) k| ≤
      price w (2^ds.length*A*1) ds := by
  obtain ⟨hc,he⟩ := iter_int (U := fun z => entry (X z) 1) hi ds k
  let f (z : Ω) := iter ds (entry (X z) 1) k
  have hm := (h.of_le hd).pair (p:=1) (by decide) hw (Rows.unit (by decide) hw) ds rfl k
  have hu : eLpNorm f 1 ((μ).restrict Set.univ) ≤ ENNReal.ofReal (price w (2^ds.length*A*1) ds) := by
    simpa only [Real.norm_eq_abs,Nat.cast_one] using (Major.close (f := f)
      (by simpa only [f,Real.norm_eq_abs] using hm) :
        eLpNorm f (1:ℕ) ((μ).restrict Set.univ) ≤ _)
  rw [Measure.restrict_univ] at hu
  have hv := (eLpNorm_mono_measure f (show (μ).restrict E ≤ μ from Measure.restrict_le_self)).trans hu
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [eLpNorm_one_eq_lintegral_enorm] at hv
  rw [integral_norm_eq_lintegral_enorm hc.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
    (ENNReal.toReal_ofReal hm.1)

theorem Rows.entry_int (hw : 0 ≤ w) (h : Rows P Set.univ 2 4 w A X)
    (hx : ∀ u, Measurable (fun z => X z u)) (k : I) :
    IntegrableOn (fun z => entry (X z) 1 k) E μ := by
  let f := fun z => entry (X z) 1 k
  have hm := (h.of_le (by decide : 0 ≤ 4)).pair (p:=1) (by decide) hw
    (Rows.unit (by decide) hw) [] rfl k
  have hu : eLpNorm f (1:ℕ) ((μ).restrict Set.univ) ≤ ENNReal.ofReal (price w (2^0*A*1) []) :=
    Major.close (f := f) (by simpa only [f,Real.norm_eq_abs,iter] using hm)
  rw [Measure.restrict_univ,Nat.cast_one] at hu
  have hh : Measurable f :=
    (show Continuous (fun x : H => (⟪x,(1:Op) (e k)⟫_ℂ).re) by fun_prop).measurable.comp (hx (e k))
  exact (memLp_one_iff_integrable.mp ⟨hh.aestronglyMeasurable,hu.trans_lt
    ENNReal.ofReal_lt_top⟩).integrableOn

theorem Rows.edge (hw : 0 ≤ w) (h : Rows P Set.univ 2 4 w A X)
    (hx : ∀ u, Measurable (fun z => X z u)) (E : Set Ω) (k : I) :
    let F (i) := ∫ z in E, entry (X z) 1 i ∂μ
    |F k + F (-k) - 2*F 0| ≤ 64*A*w^2*frequency k := by
  intro F
  have hl := h.integrated (E:=E) hw (h.entry_int hw hx) [k,-k] (by simp) 0
  have he : iter [k,-k] F 0 = -(F k+F (-k)-2*F 0) := by
    simp only [iter,TwoLoop.Return.Difference.Fourth.diff,zero_add,neg_add_cancel]
    ring
  rw [he,abs_neg] at hl
  have ht : cost k^2 ≤ 16*frequency k := by
    refine (pow_le_pow_left₀ (cost_nonneg k) (cost_le k) 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ frequency k from squareSum_nonneg _)]
    ring
  simp only [price,tariff,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cost_neg,
    List.length_cons,List.length_nil,mul_one] at hl
  norm_num at hl
  have ha := h.pos
  exact hl.trans (by nlinarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg ha (sq_nonneg w))])

end Critical.Trajectory.FirstContact.Outer.Block

