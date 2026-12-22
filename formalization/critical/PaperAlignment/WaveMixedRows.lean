import PaperAlignment.WaveMixedTail
import PaperAlignment.WaveCancelSource
import PaperAlignment.CommonShiftTape

/-! Localized rows with the original kinetic operator and the new counterterm. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveMixedRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

variable {H c : ℝ}



theorem mixed_rows (β : ℝ) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (y : Contact Ξ β) (p : Reference y), y.a = matrixHeat G hG → y.S = w^2 →
      LocalRows (cancelSource p) w C γ := by
  obtain ⟨C,γ,hC,hγ,h⟩ := mixed_diagonal_tail (by norm_num : (0:ℝ) < 1/16) 1
  refine ⟨C,γ,hC.le,hγ,?_⟩
  intro w hw hu hπ G hG y p ha hs
  have ht := show 0 < y.S/16 from div_pos y.positive (by norm_num)
  have he (x : UnitTorus) := h hw hu hπ ht (by rw [hs]; linarith)
    (by rw [hs]; nlinarith) (by rw [hs]; nlinarith) hG p.cube x
  have hd (x : UnitTorus) : ‖cancelSource p x‖ ≤ C/w^4 := by
    rw [cancel_source_eq p hG ha hs (ht:=ht) rfl]
    simpa only [inv_pow,div_eq_mul_inv] using (he x).1
  refine ⟨hd,?_⟩
  intro x R
  rcases le_total 0 R with hr|hr
  · rw [cancel_source_eq p hG ha hs (ht:=ht) rfl]
    simpa only [inv_pow,div_eq_mul_inv] using (he x).2 R hr
  refine close_of_inside (g:=0) ?_ ?_
  · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with z hz _
    exact hz
  rw [sub_zero]
  exact (hd x).trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hγ.le hr))))

def mixedRead {v : Contact Ξ β} (p : Reference v) (ω : Ξ) (u : Pair) :=
  ((v.S^3:ℝ):ℂ)*⟪cancelSource p u.1,p.R ω (cancelSource p u.2)⟫_ℂ

theorem mixed_meas {v : Contact Ξ β} (p : Reference v) (u : Pair) :
    Measurable (fun ω => mixedRead p ω u) :=
  measurable_const.mul ((innerSL ℂ _).measurable.comp
    (p.measurable.apply_continuousLinearMap _))

end Comparison
end Critical.Shield.Reset
