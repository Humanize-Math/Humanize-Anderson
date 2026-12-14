import PAM4D.HeatOrigin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PAM4D

/-- The compact group carrying the four-dimensional periodic model. The
Lebesgue Haar measure has mass `L^4`, including all finite-volume factors. -/
abbrev PAMTorus (L : ℝ) := Fin 4 → AddCircle L

def torusProjection4 (L : ℝ) (x : Coordinates 4) : PAMTorus L := fun i => (x i : AddCircle L)

theorem torusProjection4_sub (L : ℝ) (x y : Coordinates 4) :
    torusProjection4 L (x - y) = torusProjection4 L x - torusProjection4 L y := by
  funext i
  exact AddCircle.coe_sub L (x i) (y i)

theorem torusProjection4_measurePreserving (L : ℝ) [hL : Fact (0 < L)] :
    MeasurePreserving (torusProjection4 L) (periodMeasure4 L) volume := by
  have h₁ : ∀ i : Fin 4, MeasurePreserving (fun x : ℝ => (x : AddCircle L))
      (volume.restrict (Ico (0 : ℝ) L)) volume := by
    intro _
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using AddCircle.measurePreserving_mk L 0
  have hπ := measurePreserving_pi (fun _ : Fin 4 => volume.restrict (Ico (0 : ℝ) L))
    (fun _ : Fin 4 => (volume : Measure (AddCircle L))) h₁
  rw [periodMeasure4, periodCell_eq_pi hL.out, volume_pi, Measure.restrict_pi_pi]
  exact hπ

theorem torusVolume4 (L : ℝ) [hL : Fact (0 < L)] : volume (univ : Set (PAMTorus L)) = ENNReal.ofReal (L ^ 4) := by
  rw [← (torusProjection4_measurePreserving L).map_eq,
    Measure.map_apply (torusProjection4_measurePreserving L).measurable MeasurableSet.univ,
    preimage_univ, periodMeasure4, Measure.restrict_apply_univ, periodCell_volume hL.out]

def torusRepresentative4 (L : ℝ) [Fact (0 < L)] (x : PAMTorus L) : Coordinates 4 :=
  fun j => (AddCircle.measurableEquivIco L 0 (x j) : ℝ)

theorem torusRepresentative4_measurable (L : ℝ) [Fact (0 < L)] : Measurable (torusRepresentative4 L) := by
  apply measurable_pi_lambda
  intro j
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco L 0).measurable.comp (measurable_pi_apply j))

@[simp] theorem torusProjection4_representative (L : ℝ) [Fact (0 < L)] (x : PAMTorus L) :
    torusProjection4 L (torusRepresentative4 L x) = x := by
  funext j
  exact (AddCircle.measurableEquivIco L 0).symm_apply_apply (x j)

theorem torusProjection4_eq_lift (L : ℝ) {x y : Coordinates 4}
    (h : torusProjection4 L x = torusProjection4 L y) :
    ∃ k : Grid 4, x = y + gridPoint L k := by
  have hz (j : Fin 4) : (↑(x j - y j) : AddCircle L) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact congrFun h j
  choose k hk using fun j => (AddCircle.coe_eq_zero_iff L).mp (hz j)
  refine ⟨k, ?_⟩
  funext j
  have hj : (k j : ℝ) * L = x j - y j := by simpa [zsmul_eq_mul] using hk j
  change x j = y j + L * (k j : ℝ)
  linarith

/-- Periodized heat kernel on the Haar torus. It agrees with the lattice
series on every lift, including those outside the chosen fundamental cube. -/
def compactTorusHeat4 (L : ℝ) [Fact (0 < L)] (t : ℝ) (x : PAMTorus L) : ℝ :=
  periodHeat4Real L t (torusRepresentative4 L x)

theorem compactTorusHeat4_measurable (L : ℝ) [Fact (0 < L)] (t : ℝ) :
    Measurable (compactTorusHeat4 L t) :=
  (periodHeat4Real_measurable L t).comp (torusRepresentative4_measurable L)

theorem compactTorusHeat4_joint_measurable (L : ℝ) [Fact (0 < L)] :
    Measurable (fun z : ℝ × PAMTorus L => compactTorusHeat4 L z.1 z.2) := by
  refine (Measurable.ennreal_tsum (fun k : Grid 4 => ?_)).ennreal_toReal
  change Measurable (fun z : ℝ × PAMTorus L =>
    ENNReal.ofReal (euclideanHeat4 z.1 (torusRepresentative4 L z.2 + gridPoint L k)))
  have hr : Measurable (fun z : ℝ × PAMTorus L => torusRepresentative4 L z.2) :=
    (torusRepresentative4_measurable L).comp measurable_snd
  have hcoord (i : Fin 4) : Measurable (fun z : ℝ × PAMTorus L =>
      (torusRepresentative4 L z.2 + gridPoint L k) i) :=
    (measurable_pi_apply i).comp (hr.add_const _)
  unfold euclideanHeat4 squareSum
  have hsq : Measurable (fun z : ℝ × PAMTorus L =>
      ∑ i : Fin 4, ((torusRepresentative4 L z.2 + gridPoint L k) i) ^ 2) :=
    Finset.measurable_sum _ fun i _ => (hcoord i).pow_const _
  exact (((measurable_const.mul measurable_fst).pow_const 2).inv.mul
    ((hsq.neg.div (measurable_const.mul measurable_fst)).exp)).ennreal_ofReal

@[simp] theorem compactTorusHeat4_projection (L : ℝ) [Fact (0 < L)] (t : ℝ) (x : Coordinates 4) :
    compactTorusHeat4 L t (torusProjection4 L x) = periodHeat4Real L t x := by
  obtain ⟨k, hk⟩ := torusProjection4_eq_lift L (torusProjection4_representative L (torusProjection4 L x))
  unfold compactTorusHeat4 periodHeat4Real
  rw [hk, periodHeat4_add_period]

theorem compactTorusHeat4_mass (L : ℝ) [hL : Fact (0 < L)] {t : ℝ} (ht : 0 < t) :
    (∫ x, compactTorusHeat4 L t x) = 1 := by
  rw [← (torusProjection4_measurePreserving L).map_eq,
    integral_map (torusProjection4_measurePreserving L).measurable.aemeasurable
      (compactTorusHeat4_measurable L t).aestronglyMeasurable]
  simp only [compactTorusHeat4_projection]
  exact periodHeat4Real_mass hL.out ht

theorem compactTorusHeat4_semigroup (L : ℝ) [hL : Fact (0 < L)] {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x z : PAMTorus L) :
    (∫ y, compactTorusHeat4 L s (x - y) * compactTorusHeat4 L t (y - z)) =
      compactTorusHeat4 L (s + t) (x - z) := by
  have hm : Measurable (fun y => compactTorusHeat4 L s (x - y) * compactTorusHeat4 L t (y - z)) :=
    ((compactTorusHeat4_measurable L s).comp (measurable_const.sub measurable_id)).mul
      ((compactTorusHeat4_measurable L t).comp (measurable_id.sub_const _))
  conv_lhs =>
    rw [← (torusProjection4_measurePreserving L).map_eq,
      integral_map (torusProjection4_measurePreserving L).measurable.aemeasurable hm.aestronglyMeasurable]
  generalize hx : torusRepresentative4 L x = x₀
  generalize hz : torusRepresentative4 L z = z₀
  have hpX : torusProjection4 L x₀ = x := hx ▸ torusProjection4_representative L x
  have hpZ : torusProjection4 L z₀ = z := hz ▸ torusProjection4_representative L z
  rw [← hpX, ← hpZ]
  simp_rw [← torusProjection4_sub, compactTorusHeat4_projection]
  exact periodHeat4Real_semigroup hL.out hs ht x₀ z₀

end PAM4D
