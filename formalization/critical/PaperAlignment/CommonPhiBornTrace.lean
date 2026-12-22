import Critical.LoopTrace
import Critical.WardDominated
import Critical.LoopCovariance

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance commonPhiBornTraceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 790000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open ProbabilityTheory
variable {C : ℝ}
attribute [local instance] Critical.fourier_separable
open Readout
namespace ScreenCost
variable {U t θ w : ℝ}

theorem difference (hw : 0 < w) (ht : 0 < t) (hU : t ≤ U) (hu : U ≤ 2*t)
    (hl : θ ≤ 2*w) :
    0 ≤ cutoffGreenSymbol U w - cutoffGreenSymbol t w ∧
    cutoffGreenSymbol U w - cutoffGreenSymbol t w ≤ t * freeHeatSymbol (t/2) θ := by
  have he : cutoffGreenSymbol U w - cutoffGreenSymbol t w =
      cutoffGreenSymbol (U-t) w * freeHeatSymbol t w := by
    have hh : freeHeatSymbol (U-t) w * freeHeatSymbol t w = freeHeatSymbol U w := by
      rw [freeHeatSymbol,freeHeatSymbol,freeHeatSymbol,←Real.exp_add]
      congr 1
      ring
    rw [cutoffGreenSymbol,cutoffGreenSymbol,cutoffGreenSymbol,div_mul_eq_mul_div,sub_mul,hh]
    ring
  have hn : 0 ≤ cutoffGreenSymbol (U-t) w :=
    div_nonneg (sub_nonneg.mpr (freeHeatSymbol_le_one (sub_nonneg.mpr hU) hw.le)) hw.le
  rw [he]
  refine ⟨mul_nonneg hn (freeHeatSymbol_pos _ _).le,mul_le_mul
    ((cutoffGreenSymbol_le_time hw).trans (by linarith only [hu])) ?_
    (freeHeatSymbol_pos _ _).le ht.le⟩
  rw [freeHeatSymbol,freeHeatSymbol,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hl ht.le]

def trace (φ : UnitTorusMollifier) (i : Cutoff) (Q : KineticMatrix)
    (s : Finset (Grid 4)) (t : ℝ) :=
  ∑ k ∈ s, greenAt Q t k * covariance φ i.ε k

theorem trace_step (h : matrixCube Q (1/8)) (s : Finset (Grid 4))
    (hc : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∑ k ∈ s, freeHeatSymbol t (massiveFrequency 1 k) ≤ C*(1/t^2))
    (ht : 0 < t) (hU : t ≤ U) (hu : U ≤ 2*t) (hv : U ≤ 1) :
    0 ≤ trace φ i Q s U - trace φ i Q s t ∧
    trace φ i Q s U - trace φ i Q s t ≤ 4*C/t := by
  let a := matrixHeat Q h
  have hh (k : Grid 4) : 0 ≤ greenAt Q U k - greenAt Q t k ∧
      greenAt Q U k - greenAt Q t k ≤ t*freeHeatSymbol (t/2) (massiveFrequency 1 k) :=
    difference (a.pos k) ht hU hu (a.lower k)
  simp only [trace,←Finset.sum_sub_distrib,←sub_mul]
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (hh k).1 (covariance_nn _ _ _),
    le_trans (b:=∑ k ∈ s, t*freeHeatSymbol (t/2) (massiveFrequency 1 k)) ?_ ?_⟩
  · exact Finset.sum_le_sum fun k _ => (mul_le_of_le_one_right (hh k).1
      (show covariance φ i.ε k ≤ 1 from (spectrum_range _ _).2)).trans (hh k).2
  rw [←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hc _ (half_pos ht) (by linarith only [hU,hv])) ht.le).trans_eq ?_
  field_simp
  <;> ring

end ScreenCost
end Critical.Trajectory.FirstContact.Outer
