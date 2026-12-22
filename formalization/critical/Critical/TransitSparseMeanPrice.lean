import Critical.TransitSparseRootMean
import Critical.AnnulusEvenBound

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseMeanPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "μ" => (volume : Measure UnitTorus)
variable {S : Set Ω} {n : ℕ}
local notation "ν" => (Measure.restrict (P : Measure Ω) S)

private theorem squareLp {Y : Ω → ℝ} (hb : 0 ≤ B)
    (hy : ∀ z, 0 ≤ Y z) :
    eLpNorm (fun z => (Y z)^2) n ν ≤ ENNReal.ofReal (B^2) ↔
      eLpNorm Y ((2*n : ℕ):ℝ≥0∞) ν ≤ ENNReal.ofReal B := by
  have h := eLpNorm_norm_rpow («μ» := ν) (p := (n:ℝ≥0∞)) Y (show 0 < ((2:ℕ):ℝ) by norm_num)
  have he : eLpNorm (fun z => (Y z)^2) n ν =
      eLpNorm Y ((2*n : ℕ):ℝ≥0∞) ν ^ 2 := by
    simpa only [Real.norm_of_nonneg (hy _),Real.rpow_natCast,ENNReal.rpow_natCast,
      Nat.cast_mul,ENNReal.ofReal_natCast,mul_comm (n:ℝ≥0∞)] using h
  rw [he,ENNReal.ofReal_pow hb,← ENNReal.rpow_natCast,← ENNReal.rpow_natCast]
  exact ENNReal.rpow_le_rpow_iff (by norm_num)

theorem rms_moment (E : Set UnitTorus) (F : Ω → UnitTorus → ℝ)
    (hm : Measurable (Function.uncurry F)) (hp : ∀ z u, 0 ≤ F z u)
    (hb : ∀ z, ∃ d : ℝ, ∀ u, F z u ≤ d) (hB : 0 ≤ B) (hn : 0 < n)
    (hc : ∀ u, eLpNorm (fun z => F z u) ((2*n:ℕ):ℝ≥0∞) ν ≤ ENNReal.ofReal B) :
    eLpNorm (fun z => rms E (F z)) ((2*n:ℕ):ℝ≥0∞) ν ≤ ENNReal.ofReal B := by
  have he := (measureReal_nonneg : 0 ≤ (μ).real E)
  let G (z : Ω) := Real.sqrt (∫ u in E, (F z u)^2 ∂μ)
  have hg : eLpNorm G ((2*n:ℕ):ℝ≥0∞) ν ≤ ENNReal.ofReal (Real.sqrt ((μ).real E)*B) := by
    apply (squareLp (Y := G) (by positivity) (fun _ => Real.sqrt_nonneg _)).mp
    have hu := Shield.Density.integrate_restricted (P := P) ((μ).restrict E)
      (fun z u => (F z u)^2) (hm.pow_const (2:ℕ)) (fun _ _ => sq_nonneg _) (sq_nonneg B)
      (fun z => by
        obtain ⟨d,hd⟩ := hb z
        exact ⟨d^2,fun u => pow_le_pow_left₀ (hp z u) (hd u) 2⟩) hn
      (fun u => (squareLp (S:=S) hB (fun z => hp z u)).mpr (hc u))
    have hG z : G z^2 = ∫ u in E, (F z u)^2 ∂μ :=
      Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
    rw [mul_pow,Real.sq_sqrt he]
    rw [funext hG]
    simpa only [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter] using hu
  change eLpNorm ((Real.sqrt ((μ).real E))⁻¹ • G) _ _ ≤ _
  rw [eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hg bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  rcases eq_or_lt_of_le he with h|h
  · rw [← h,Real.sqrt_zero,mul_zero,zero_mul]; exact hB
  rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne',one_mul]

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
