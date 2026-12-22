import Critical.AlarmColumnCenter
import Critical.AlarmColumnSplices
import Critical.AlarmColumnSchedule

/-! Removing the spatial mean costs at most a factor two both in
uniform size and in the first moment of changes at the same point. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set Function Seed Method Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance columnReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance columnReadTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 690000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V U : Z → UnitTorusOperator}

def rawSlot (x : ℝ) (p : UnitTorus) (T : UnitTorusOperator) :=
  unitHeat (show 0 < radiusTime x/8 by have := pos x; positivity) (T unitVector) p

theorem raw_at {x w : ℝ} (hw : 0 < w) (he : Real.exp x = w)
    (p : UnitTorus) (T : UnitTorusOperator) :
    rawSlot x p T = unitHeat (show 0 < w^2/8 by positivity) (T unitVector) p := by
  subst w
  rfl

theorem raw_meas (hm : Measurable (fun z => V z unitVector)) (x : ℝ) (p : UnitTorus) :
    Measurable (fun z => rawSlot x p (V z)) :=
  (innerSL ℂ (physicalHeatVector (show 0 < radiusTime x/8 by have := pos x; positivity)
    p)).measurable.comp hm

theorem raw_int (h : Observable V) (x : ℝ) (p : UnitTorus) :
    Integrable (fun z => rawSlot x p (V z)) μ := by
  obtain ⟨B,hB⟩ := h.bound
  let f := physicalHeatVector (show 0 < radiusTime x/8 by have := pos x; positivity) p
  refine (integrable_const (‖f‖*(B*‖unitVector‖))).mono'
    (raw_meas h.meas x p).aestronglyMeasurable (.of_forall fun z => ?_)
  exact (norm_inner_le_norm f _).trans (mul_le_mul_of_nonneg_left (((V z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))) (norm_nonneg _))

theorem evaluation_raw (h : Observable V) (x : ℝ) (p : UnitTorus)
    (hz : (∫ z, evaluation μ V x z p ∂μ) = 0) (z : Z) :
    evaluation μ V x z p = rawSlot x p (V z) - ∫ y, rawSlot x p (V y) ∂μ := by
  let c := unitHeat (show 0 < radiusTime x/8 by have := pos x; positivity)
    ((Complex.ofReal (∫ z, Kernel.constant V z ∂μ)) • unitVector) p
  have he (z) : evaluation μ V x z p = rawSlot x p (V z)-c := inner_sub_right _ _ _
  simp_rw [he] at hz
  rw [integral_sub (raw_int h _ _) (integrable_const _),integral_const,
    measureReal_univ_eq_one,one_smul,sub_eq_zero] at hz
  rw [he,hz]

theorem centered_first (h : Observable V) (g : Observable U) (x : ℝ) (p : UnitTorus)
    (hz : (∫ z, evaluation μ V x z p ∂μ) = 0)
    (hy : (∫ z, evaluation μ U x z p ∂μ) = 0) :
    (∫ z, ‖evaluation μ V x z p-evaluation μ U x z p‖ ∂μ) ≤
      2 * ∫ z, ‖rawSlot x p (V z) - rawSlot x p (U z)‖ ∂μ := by
  let F (z) := rawSlot x p (V z) - rawSlot x p (U z)
  have hi : Integrable F μ := (raw_int h _ _).sub (raw_int g _ _)
  let c := ∫ z, F z ∂μ
  have he (z) : evaluation μ V x z p-evaluation μ U x z p = F z-c := by
    rw [evaluation_raw h x p hz,evaluation_raw g x p hy]
    unfold F c
    rw [show (∫ z, F z ∂μ) = _ from integral_sub (raw_int h _ _) (raw_int g _ _)]
    abel
  simp_rw [he]
  refine (integral_mono (hi.sub (integrable_const c)).norm
    (hi.norm.add (integrable_const ‖c‖)) (fun z => norm_sub_le (F z) c)).trans ?_
  change (∫ z, ‖F z‖ + ‖c‖ ∂μ) ≤ _
  rw [integral_add hi.norm (integrable_const _),integral_const,measureReal_univ_eq_one,
    one_smul,two_mul]
  exact add_le_add le_rfl (norm_integral_le_integral_norm F)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)

theorem read_column {V : Space Ω → UnitTorusOperator} (h : Observable V)
    (T : Tape j → UnitTorusOperator) (hm : ∀ f, Measurable (fun u => T u f))
    (hv : ∀ z, V z = T (m.data W φ i r j z))
    (hc : ∀ a u f, T (move a u) (torusTranslationIsometry a f) =
      torusTranslationIsometry a (T u f))
    (x : ℝ) (hj : j < r.k) {M E D α w : ℝ} (hw : 0 < w) (hd : 0 < D)
    (hp : w + m.padding φ i r j ≤ D*w/12) (hM : 0 ≤ M)
    (hb : ∀ p u, ‖rawSlot x p (T u)‖ ≤ M/2)
    (hl : ∀ p R, D*w/4 ≤ R → ∀ u v : Tape j,
      (∀ a, ∀ y ∈ Metric.closedBall p R, (u a y).re = (v a y).re) →
      ‖rawSlot x p (T u) - rawSlot x p (T v)‖ ≤ E * Real.exp (-(4*α * (R/w)))) :
    ColumnMix (supply P) (evaluation (supply P) V x) M E D α w ∧
      ∀ p, (∫ z, evaluation (supply P) V x z p ∂(supply P)) = 0 := by
  have hz := tape_center W φ i m r j h T hm hv hc x
  let c (p) := ∫ y, rawSlot x p (V y) ∂(supply P)
  let f (p : UnitTorus) (u : Tape j) := rawSlot x p (T u)-c p
  have he : evaluation (supply P) V x = fun z p => f p (m.data W φ i r j z) := by
    funext z p
    rw [evaluation_raw h x p (hz p),hv z]
  refine ⟨?_,hz⟩
  rw [he]
  refine column_mix W φ i m r j hj hw hd hp f
    (fun p => (raw_meas (hm unitVector) x p).sub measurable_const) hM ?_ ?_ ?_
  · intro p u
    have hh : ‖c p‖ ≤ M/2 := by
      refine (norm_integral_le_of_norm_le (integrable_const (M/2))
        (.of_forall fun z => ?_)).trans_eq (by simp)
      rw [hv]
      exact hb p _
    exact (norm_sub_le _ _).trans ((add_le_add (hb p u) hh).trans_eq (add_halves _))
  · rw [he] at hz
    exact hz
  · intro p R hR u v hu
    unfold f
    rw [sub_sub_sub_cancel_right]
    exact hl p R hR u v hu

end Critical.Shield.Alarm.Mass
