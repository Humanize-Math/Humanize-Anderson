import Critical.ClockQuarticRep

/-! Raw and projected one-slot profiles produce the same symmetric Fourier difference. -/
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


namespace Character
open Quadrature Shield.Method


open Shield.Alarm.Mass.Force
variable [IsProbabilityMeasure μ]



namespace Quartic







variable {x : ℝ} {V : Z → UnitTorusOperator}

omit [IsProbabilityMeasure μ] in
private theorem of_test (hs : Mean.Symmetric V) {F : Rel → ℂ} (hc : Continuous F)
    {c : ℂ} (h : ∀ k, average μ V (k,k)-c =
      ∫ z : Rel, read x (k,k) (0,z 0) * F z) : Models x (Projection.mode μ V) F := by
  let T (k : Grid 4) (z : Rel) := (read x (k,k) (0,z 0)*F z).re
  have hh (k : Grid 4) : Rep (Projection.mode μ V k-c.re) (T k) := by
    have hu : Continuous (fun z : Rel => read x (k,k) (0,z 0) * F z) :=
      ((read_cont x _).comp (continuous_const.prodMk (continuous_apply 0))).mul hc
    refine ⟨Complex.continuous_re.comp hu,?_⟩
    rw [← mode_real hs,← Complex.sub_re,h]
    exact (integral_re (hu.integrable_of_hasCompactSupport
      (μ:=volume) (HasCompactSupport.of_compactSpace _))).symm
  intro k
  have he (z : Rel) : T 0 z-(T k z+T (-k) z)/2 = raw x z k * (F z).re := by
    simp only [T,diagonal_read,Projection.read_zero,one_mul,Projection.read_neg,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    simp only [Projection.read,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,raw]
    ring
  have hh' := (hh 0).sub (((hh k).add (hh (-k))).div 2)
  rw [funext he,show (Projection.mode μ V 0-c.re) -
      (Projection.mode μ V k-c.re + (Projection.mode μ V (-k)-c.re))/2 =
        symGap (Projection.mode μ V) k by unfold symGap;ring] at hh'
  exact hh'

theorem model_first (hl : Limited (fun _ : Fin 1 => V)) (hs : Stationary μ V x)
    (hv : Mean.Symmetric V) : Models x (Projection.mode μ V) (Mean.first μ V x) :=
  of_test hv (Mean.first_cont _ _ hl) (c:=0) (fun k => by rw [sub_zero,measured hl hs k])

theorem model_projected (hl : Limited (fun _ : Fin 1 => V)) (hs : Stationary μ V x)
    (hv : Mean.Symmetric V) : Models x (Projection.mode μ V)
      (removeCumulantDiagonal (radiusTime x/16) (Mean.first μ V x)) :=
  of_test hv (wilsonRelativeZeroMass_continuous (peeling x) (Mean.first_cont _ _ hl))
    (tested_remove hl hs)

def observed (G : KineticMatrix) (k : Grid 4) (t : ℝ) (f : Grid 4 → ℝ) : ℝ :=
  Stable.seminorm ((2:ℝ) • G) k t (f 0 - f k - axisValue (matrix f) k)/(1+axisValue G k)^2

theorem Models.price_bound {F : Rel → ℂ} {f : Grid 4 → ℝ} (h : Models x f F)
    (hc : Continuous F) (he : ∀ k, f (-k) = f k)
    (hG : matrixCube G (1/8)) (hx : radiusTime x ≤ 2*radiusTime t)
    (hu : radiusTime x ≤ 1) (k : Grid 4) :
    |observed G k t f| ≤ 2*price * Mean.rawCost x F := by
  let W := uvScaledExteriorWeight (n:=1) (L:=1) (Real.exp x) 8
  let a := axisValue G k
  let H := 1+a
  let w := Stable.damp ((2:ℝ) • G) k t
  have ha : 0 ≤ a := form_nonneg hG _
  have hH : 0 < H := by unfold H; positivity
  have hw : 0 < w := Real.exp_pos _
  have ht := Mass.pos t
  have hs := Mass.pos x
  have hp := price_pos
  have hW : Continuous W := uvScaledExteriorWeight_continuous _ _ _
  have hi : Integrable (fun z => W z * ‖F z‖) :=
    (hW.mul hc.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc' : Mean.rawCost x F = radiusTime x * ∫ z, W z * ‖F z‖ := by
    simp only [Mean.rawCost,scaledCumulantNorm,zpow_ofNat,W,radiusTime]
  rw [observed,Stable.seminorm,(h.bound he k).eq,abs_div,abs_div,
    abs_of_pos (Mass.pos t),abs_of_pos (sq_pos_of_pos hH),hc',div_le_iff₀ (sq_pos_of_pos hH),
    div_le_iff₀ ht]
  rw [← integral_const_mul]
  have hi' := (h.bound he k).int.const_mul w
  refine (abs_integral_le_integral_abs).trans ?_
  have hright : 2*price*(radiusTime x * ∫ z, W z * ‖F z‖)*H^2*radiusTime t =
      ∫ z, 2*price*(radiusTime x*(W z * ‖F z‖))*H^2*radiusTime t := by
    rw [integral_mul_const,integral_mul_const,integral_const_mul,integral_const_mul]
  rw [hright]
  refine integral_mono hi'.abs ((((hi.const_mul _).const_mul _).mul_const _).mul_const _) ?_
  intro z
  have hz : 0 ≤ W z := zero_le_one.trans (uvScaledExteriorWeight_one_le (Real.exp_pos _) _ _)
  change |w*(remove (raw x z) k*(F z).re)| ≤ 2*price*(radiusTime x*(W z * ‖F z‖))*H^2*radiusTime t
  rw [← mul_assoc,abs_mul,abs_mul,abs_of_pos hw]
  have h₀ := mul_le_mul (raw_bound hG hx hu k z) (Complex.abs_re_le_norm (F z))
    (abs_nonneg _) (mul_nonneg (by positivity) (scale_nonneg _ _))
  apply h₀.trans
  change price*H^2*(radiusTime x^2*W z)*‖F z‖ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ price*H^2*radiusTime x*W z*‖F z‖)]

end Quartic
end Character
end Critical.TwoLoop.Physical
