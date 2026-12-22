import Critical.TransitSparseLocal
import Critical.AnnulusEvenBound

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseInputsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Sparse
open Tangent.Even
open scoped ENNReal

variable {μ : Measure Y} {f g d : Y → ℝ} {F G H M : ℝ} {n : ℕ}

theorem mixed_product (hf : Bound μ (2*n) f F) (hg : Bound μ (2*n) g G) :
    Bound μ n (fun z => f z * g z) (F*G) := by
  refine ⟨mul_nonneg hf.pos hg.pos,hf.measured.mul hg.measured,?_⟩
  haveI ht : ENNReal.HolderTriple ((2*n:ℕ):ℝ≥0∞) ((2*n:ℕ):ℝ≥0∞) (n:ℝ≥0∞) := by
    constructor
    rw [Nat.cast_mul,Nat.cast_ofNat,ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)),
      ← add_mul,← two_mul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  rw [ENNReal.ofReal_mul hf.pos]
  exact (eLpNorm_smul_le_mul_eLpNorm (hpqr := ht) hg.measured hf.measured).trans
    (mul_le_mul hf.upper hg.upper (zero_le _) (zero_le _))

theorem compound (hμ : μ univ ≤ 1) (hm : 0 ≤ M) (hf : Bound μ 64 f F)
    (hg : Bound μ 32 g G) (hd : Bound μ 32 d H) :
    Bound μ 16 (fun z => M*(f z*g z + d z*(f z*f z))) (M*(F*G + H*(F*F))) := by
  have hf' : Bound μ 32 f F := by
    refine ⟨hf.pos,hf.measured,?_⟩
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num :
      ((32:ℕ):ℝ≥0∞) ≤ ((64:ℕ):ℝ≥0∞)) hf.measured).trans ?_
    exact (mul_le_of_le_one_right bot_le
      (ENNReal.rpow_le_one hμ (by norm_num))).trans hf.upper
  have h₁ := mixed_product (n:=16) hf' hg
  have h₂ := mixed_product (n:=16) hd (mixed_product (n:=32) hf hf)
  have he := (h₁.add h₂ (by decide)).scale M
  rw [Real.norm_of_nonneg hm] at he
  exact he

theorem allocation {t e m T : ℝ} (ht : 0 < t) (he : 0 ≤ e)
    (hc : m*(F*G + H*(F*F)) ≤ T) :
    m/t*e * (F*G + H*(F*F)) ≤ T/t*e := by
  rw [mul_right_comm _ e,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc ht.le) he

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
