import Critical.MaskKineticForm
import FixedMass.ScreeningTranslate
import Critical.OriginBeamControl

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamSlopeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

open Shield (testing)
namespace Slope

def step (l : Fin 4) (h : ℝ) : UnitTorus :=
  torusProjection4 1 (fun i => if i = l then h else 0)

def change (l : Fin 4) (h : ℝ) (f : H) : H :=
  (h:ℂ)⁻¹ • (torusTranslationIsometry (-(step l h)) f - f)

variable (l : Fin 4) {h : ℝ}

theorem size (hh : 0 < h) : ‖step l h‖ ≤ h := by
  apply (pi_norm_le_iff_of_nonneg hh.le).mpr
  intro i
  change ‖((↑(if i = l then h else 0 : ℝ)) : AddCircle (1:ℝ))‖ ≤ h
  split_ifs
  · rcases le_total h (1/2) with h₀|h₀
    · rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2
        (by simpa only [abs_of_pos hh,abs_one] using h₀),abs_of_pos hh]
    · exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (by simpa using h₀)
  · simpa only [AddCircle.coe_zero,norm_zero] using hh.le

theorem inside (hh : 0 < h) (hf : Inside f x r) :
    Inside (change l h f) x (r+h) := by
  let v := -(step l h)
  have hm : MeasurePreserving (fun z : UnitTorus => z-v) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-v))
  have hs : Inside (torusTranslationIsometry v f) x (r+h) := by
    filter_upwards [torusTranslationIsometry_coe v f,
      hm.quasiMeasurePreserving.ae hf] with z hz ht
    intro hi
    rw [hz]
    apply ht
    intro ho
    apply hi
    change z-v ∈ testing r x at ho
    rw [testing,Metric.mem_closedBall] at ho ⊢
    have hv : dist z (z-v) ≤ h := by
      rw [dist_eq_norm,sub_sub_cancel,norm_neg]
      exact size l hh
    exact (dist_triangle z (z-v) x).trans (by linarith only [hv,ho])
  apply Inside.smul
  rw [sub_eq_add_neg,← neg_one_smul ℂ f]
  exact hs.add ((hf.mono (by linarith only [hh])).smul _)

theorem bound (hh : 0 < h) (f : H) : ‖change l h f‖ ≤ 2/h*‖f‖ := by
  rw [change,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hh.le]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ h⁻¹)).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact le_of_eq (by ring)

theorem sub (h : ℝ) (f g : H) : change l h f-change l h g = change l h (f-g) := by
  simp only [change,map_sub,← smul_sub]
  congr 1
  abel

private theorem translate_repr (y : UnitTorus) (f : UnitTorusL2) (k : PAM4D.Grid 4) :
    (torusOperatorFourierBasis 1).repr (torusTranslationIsometry y f) k =
      conj (compactTorusCharacter 1 k (-y)) * (torusOperatorFourierBasis 1).repr f k := by
  let T := torusTranslationIsometry y
  have hh := T.inner_map_map (T.symm (torusOperatorMode 1 k)) f
  rw [T.apply_symm_apply] at hh
  simp only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
  refine hh.trans ?_
  rw [show T.symm = torusTranslationIsometry (-y) from torusTranslationIsometry_symm y,
    torusTranslationIsometry_mode,inner_smul_left]

def symbol (h p : ℝ) : ℂ :=
  (h:ℂ)⁻¹ * (Complex.exp (Complex.I * ((h*p:ℝ):ℂ)) - 1)

theorem repr (h : ℝ) (f : H) (k : I) :
    (torusOperatorFourierBasis 1).repr (change l h f) k =
      symbol h (periodicFrequency 1 k l) * (torusOperatorFourierBasis 1).repr f k := by
  rw [change,map_smul,map_sub,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sub,Pi.sub_apply,
    translate_repr,neg_neg,step,compactTorusCharacter_projection,spatialCharacter,
    ← Complex.ofReal_sum]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← Complex.exp_conj,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  rw [mul_comm (periodicFrequency 1 k l) h]
  unfold symbol
  simp only [smul_eq_mul]
  ring

end Slope

end Residual
end Critical.Trajectory.FirstContact.Outer

