import Critical.ShortLocalRange

/-! The inverse quarter heat in a Fourier multiplier is canceled
before estimating it. Every factor then has positive heat time. -/
noncomputable section
namespace Critical.ShortTest.ShortAt.Locality
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open Trajectory.FirstContact Decay RealAxis.HeatSymbol Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000

variable {l : C(UnitTorus,ℝ)} {S T : UnitTorusOperator} {δ κ w M N K c B : ℝ}

variable {v C s t : ℝ} (z : Record.Box)

theorem heat_mul (ht : 0 < t) :
    heat (a z) t = green (a z) t * Screen.corr (a z) t := by
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.mul_apply,heat_repr _ ht,green_repr _ ht,Screen.corr_repr _ ht,
    ← mul_assoc,← Complex.ofReal_mul,cutoffGreenSymbol_mul_correctionSymbol ht ((a z).pos k)]

theorem Range.correction (h : Range l v C δ B) (hv : 0 < v) (ht : 0 < t) (hu : t ≤ v^2) :
    Pair l (Screen.corr (a z) t) (C/t) := by
  have hh := h.corr z (Real.sqrt_pos.mpr ht) (Real.sqrt_le_iff.mpr ⟨hv.le,hu⟩)
  rwa [Real.sq_sqrt ht.le] at hh

theorem Range.heating (h : Range l v C δ B) (hv : 0 < v) (ht : 0 < t) (hu : t ≤ v^2) :
    Pair l (heat (a z) t) (2*C) := by
  have hh := h.free z (Real.sqrt_pos.mpr ht) (Real.sqrt_le_iff.mpr ⟨hv.le,hu⟩)
  rw [Real.sq_sqrt ht.le] at hh
  rw [heat_mul _ ht]
  exact (hh.mul (h.correction z hv ht hu)).mono (le_of_eq (by field_simp; ring))

private theorem quarter_repr (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (quarter w z u) k =
      (freeHeatSymbol (w^2/4) ((a z).ω k) : ℂ) * (torusOperatorFourierBasis 1).repr u k := by
  rw [quarter,torusFourierMultiplier_repr,HeatVectors.price,← Real.exp_neg,freeHeatSymbol]
  congr 3
  ring

private theorem quarter_injective : Function.Injective (quarter w z) := by
  intro u v huv
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have h := congrArg (fun x => (torusOperatorFourierBasis 1).repr x k) huv
  dsimp only at h
  rw [quarter_repr,quarter_repr] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (freeHeatSymbol_pos _ _).ne') h

theorem Range.quarter_pair (h : Range l v C δ B) (hw : 0 < w) (hu : w ≤ v) :
    Pair l (quarter w z) (2*C) := by
  have hp : 0 < w^2/4 := by positivity
  have he : quarter w z = heat (a z) (w^2/4) := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [quarter_repr,heat_repr _ hp]
  rw [he]
  exact h.heating z (hw.trans_le hu) hp
    ((div_le_self (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans (pow_le_pow_left₀ hw.le hu 2))

private theorem scalar_piece (ht : 0 < t) {x : ℝ} (hx : 0 < x) :
    freeHeatSymbol (w^2/4) x * (w^2*(freeHeatSymbol (t/2-w^2/4) x *
      (correctionSymbol (t/2) x - correctionSymbol t x))) = w^2*correctionSymbol t x := by
  have hf : freeHeatSymbol (w^2/4) x * freeHeatSymbol (t/2-w^2/4) x =
      freeHeatSymbol (t/2) x := by
    unfold freeHeatSymbol
    rw [← Real.exp_add]
    congr 1
    ring
  have hq : freeHeatSymbol (t/2) x * freeHeatSymbol (t/2) x = freeHeatSymbol t x := by
    unfold freeHeatSymbol
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_left_comm _ (w^2),← mul_assoc (freeHeatSymbol _ _), hf,← Contact.half_correction ht hx,
    ← mul_div_assoc,hq,← cutoffGreenSymbol_mul_correctionSymbol ht hx]
  field_simp [(cutoffGreenSymbol_pos ht hx).ne']

theorem piece_eq (hs : w^2 ≤ time s) :
    piece z hs = ((w^2:ℝ):ℂ) • (heat (a z) (time s/2-w^2/4) *
      (Screen.corr (a z) (time s/2) - Screen.corr (a z) (time s))) := by
  have ht := time_pos s
  have he : 0 < time s/2-w^2/4 := by linarith only [ht,hs]
  ext u : 1
  apply quarter_injective z
  rw [← ContinuousLinearMap.mul_apply,(piece_identity z hs).2]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [quarter_repr,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply,map_sub,map_smul,lp.coeFn_smul,lp.coeFn_sub,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul,heat_repr _ he,Screen.corr_repr _ (half_pos ht),Screen.corr_repr _ ht,
    RealAxis.HeatSymbol.L,torusFourierMultiplier_repr]
  have hx := congrArg Complex.ofReal (scalar_piece (w := w) ht ((a z).pos k))
  simp only [Complex.ofReal_mul,Complex.ofReal_sub] at hx
  linear_combination - ((torusOperatorFourierBasis 1).repr u k) * hx

end Critical.ShortTest.ShortAt.Locality
