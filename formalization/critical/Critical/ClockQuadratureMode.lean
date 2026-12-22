import Critical.ClockQuadratureTarget

/-! Spectral decomposition of the measured zero-mode energy in normalized coordinates. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}




/-- Actual centered two-point spectral coefficient; the mean removed here is scalar. -/
def spectral (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  ∫ z, ‖Mass.coeff (r.field j t z unitVector - (M r j 0 t : ℂ) • unitVector) k‖^2 ∂μ

def modeRatio (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  spectral r j t k / r.profile j t

variable [IsProbabilityMeasure μ]

theorem Valid.spectral_sum (h : Valid r j)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    HasSum (fun k => multiplier v.p.a t k * spectral r j t k) (connectedEnergy r j 0 t) := by
  obtain ⟨B,hb,hu⟩ := h.bounded
  let V := r.field j t
  let a := v.p.a
  let H := Visit.Retained.fieldCost B (radiusTime (r.logRadius (j+1))) s.δ
  let m := M r j 0 t
  let w (z : Z) := V z unitVector - (m:ℂ) • unitVector
  let F (k : Grid 4) (z : Z) := multiplier a t k * ‖Mass.coeff (w z) k‖^2
  have hw : Measurable w := (r.measurable_field h.regular h.index ht unitVector).sub
    measurable_const
  have hv (z : Z) : ‖w z‖ ≤ H+|m| := by
    have he : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact ((V z).le_opNorm _).trans (by rw [he,mul_one]
                                          exact r.bound_field h.regular h.index hb hu ht z)
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,he,mul_one]
  have hm (k : Grid 4) : Measurable (F k) := by
    have hg : Measurable (fun z => Mass.coeff (w z) k) :=
      (innerSL ℂ (torusOperatorMode 1 k)).measurable.comp hw
    exact measurable_const.mul (hg.norm.pow_const _)
  have he : HasSum (fun k => ∫ z, F k z ∂μ) (connectedEnergy r j 0 t) := by
    refine hasSum_integral_of_dominated_convergence (F := F)
      (fun k _ => multiplier a t k * (H+|m|)^2) (fun k => (hm k).aestronglyMeasurable)
      ?_ (.of_forall fun _ => (multiplier_sum a t).mul_right _)
      (integrable_const _) (.of_forall fun z => energy_sum a t (w z))
    intro k
    filter_upwards with z
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (multiplier_pos a t k),
      abs_of_nonneg (sq_nonneg ‖Mass.coeff (w z) k‖)]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      (multiplier_pos a t k).le
    exact (norm_inner_le_norm _ _).trans (by
      rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]; exact hv z)
  simpa only [F,integral_const_mul] using he

open Quadrature

theorem Valid.density_eq (h : Valid r j)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (ha : v.p.a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det) (hb : 0 < B r j G t) :
    density r j G t = 2*Real.exp (-(2*radiusTime t))*
      (wt G (radiusTime t) * ∑' k, gauss G (radiusTime t) 1 k * modeRatio r j t k) := by
  have h₀ : 0 < r.profile j t := (div_pos_iff_of_pos_right hg).mp hb
  have he := ((h.spectral_sum ht).mul_left (ground t)).div_const (B r j G t)
  rw [density,← he.tsum_eq,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h₁ : freeHeatSymbol (radiusTime t) (v.p.a.ω k) =
      Real.exp (-(radiusTime t))*gauss G (radiusTime t) 1 k := by
    rw [freeHeatSymbol,ha,matrixSymbol,gauss,arg,← Real.exp_add]
    congr 1
    ring
  rw [multiplier,h₁,ground,modeRatio,wt,B,show -(2*radiusTime t) =
    -(radiusTime t)+ -(radiusTime t) by ring,Real.exp_add]
  field_simp
  ring

end Critical.TwoLoop.Physical

