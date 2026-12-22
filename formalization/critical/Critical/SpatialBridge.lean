import Critical.SpatialCells
import Critical.ShortLift
import FixedMass.ScreeningCorrectionKernel

/-! Factor the difference between comparable corrections through
two identical heat operators. The middle multiplier is in units
of the smaller observation radius. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 120000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}
open ShortTest ShortTest.ShortAt
variable {c R : ℝ} {a₀ : RealAxis.HeatSymbol} {U V : UnitTorusOperator}
  {y y' : Contact Z β}

private theorem scalar_bridge (hs : 0 < s) (ht : s ≤ t) (hx : 0 < R) :
    0 < correctionSymbol t R / (freeHeatSymbol (s/4) R)^2 ∧
    correctionSymbol t R / (freeHeatSymbol (s/4) R)^2 ≤ 2/s := by
  have hp := hs.trans_le ht
  have hh := freeHeatSymbol_pos (s/4) R
  refine ⟨div_pos (correctionSymbol_pos hp hx) (sq_pos_of_pos hh),?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hh)]
  refine (correctionSymbol_le_halfHeat hp hx).trans (mul_le_mul
    (div_le_div_of_nonneg_left (by norm_num) hs ht) ?_
    (freeHeatSymbol_pos _ _).le (by positivity))
  rw [sq,freeHeatSymbol,freeHeatSymbol,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ht hx.le]

theorem bridge_factor (a : RealAxis.HeatSymbol) (hs : 0 < s) (ht : s ≤ t) :
    ∃ B : UnitTorusOperator, ‖B‖ ≤ 2/s ∧
      Screen.corr a t = heat a (s/4) * B * heat a (s/4) := by
  let b (k : Grid 4) : ℂ := ↑(correctionSymbol t (a.ω k) / (freeHeatSymbol (s/4) (a.ω k))^2)
  have hc : 0 ≤ 2/s := by positivity
  have hb (k) : ‖b k‖ ≤ 2/s := by
    obtain ⟨hp,hle⟩ := scalar_bridge hs ht (a.pos k)
    unfold b
    rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact hle
  refine ⟨torusFourierMultiplier b hc hb,torusFourierMultiplier_norm_le _ _ _,?_⟩
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have he : 0 < s/4 := by positivity
  simp only [ContinuousLinearMap.mul_apply,Screen.corr_repr a (hs.trans_le ht),
    heat_repr _ he,torusFourierMultiplier_repr,b,Complex.ofReal_div,Complex.ofReal_pow]
  have hne := Complex.ofReal_ne_zero.mpr (freeHeatSymbol_pos (s/4) (a.ω k)).ne'
  field_simp
  ring

theorem bridge_middle (a : RealAxis.HeatSymbol) (hw : 0 < w) (hs : 0 < s) (ht : s ≤ t) :
    ∃ B : UnitTorusOperator, ‖B‖ ≤ 4 * (Real.sqrt s/w)^(-2:ℝ) ∧
      ((w^2:ℝ):ℂ) • (Screen.corr a s - Screen.corr a t) =
        heat a (s/4) * B * heat a (s/4) := by
  obtain ⟨C,hC,hc⟩ := bridge_factor a hs le_rfl
  obtain ⟨D,hD,hd⟩ := bridge_factor a hs ht
  refine ⟨((w^2:ℝ):ℂ) • (C-D),?_,?_⟩
  · refine (norm_smul_le ((w^2:ℝ):ℂ) (C-D)).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
      Real.rpow_neg (by positivity : 0 ≤ Real.sqrt s/w),
      Real.rpow_two,div_pow,Real.sq_sqrt hs.le]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hC hD))
      (sq_nonneg _)).trans_eq (by field_simp; ring)
  · rw [hc,hd,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul]

def scaled (w : ℝ) (A : Readout.Hamiltonian) : Readout.Hamiltonian := ((w^2:ℝ):ℂ) • A

theorem scaled_inv {A : Readout.Hamiltonian} (hw : 0 < w) (h : IsDomainInverse A U) :
    IsDomainInverse (scaled w A) (ShortLift.R w U) := by
  have hv : ((w^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hw).ne'
  have hd (x) : ShortLift.R w U x ∈ UnitTorusDomain :=
    UnitTorusDomain.smul_mem (((w^2)⁻¹:ℝ):ℂ) (h.inDomain x)
  refine ⟨hd,?_,?_⟩
  · intro x
    have hh : (⟨ShortLift.R w U x,hd x⟩ : UnitTorusDomain) =
        (((w^2)⁻¹:ℝ):ℂ) • (⟨U x,h.inDomain x⟩ : UnitTorusDomain) := rfl
    rw [hh,scaled,LinearMap.smul_apply,map_smul,h.apply_inverse,Complex.ofReal_inv,
      smul_inv_smul₀ hv]
  · intro x
    rw [scaled,LinearMap.smul_apply,ShortLift.R,ContinuousLinearMap.smul_apply,
      map_smul,h.inverse_apply,Complex.ofReal_inv,inv_smul_smul₀ hv]

end Critical.Shield.Spatial
