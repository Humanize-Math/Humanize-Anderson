import Critical.ClockBoxTrace

/-! Absolute error of the fourth contraction, with a Gaussian on each free momentum. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}






open Quadrature


namespace FourPoint
open Triple

variable {G : KineticMatrix} {F : Grid 4 → ℝ} {t d b X w η : ℝ} {k : Grid 4}

theorem price (r : Rule G t d) (hh : testSum G t b F (2*X)) (hw : |w| ≤ 1) (hη : 0 ≤ η)
    (h : ∀ l, gauss G t (1/2) l * |w*b*(F l-BoxSum.shape G t k l)| ≤ η) :
    |w*(X-2*b*κ*treesRaw G k t)| ≤ 136*η+1728000*|b| *d^2 := by
  let L := BoxSum.shape G t k
  let M := wt G t * (∑' l, gauss G t 1 l * L l)
  have he := BoxSum.approx r k
  have hp := mul_pos (sq_pos_of_pos r.time) r.positive
  have ht : 0 < wt G t := hp
  have hm : testSum G t b L (4*b*M) := by
    rw [show 4*b*M = 4*b*wt G t*(∑' l, gauss G t 1 l * L l) by unfold M; ring]
    exact he.summable.hasSum.mul_left _
  have hx : |w*(2*X-4*b*M)| ≤ 272*η := by
    have hu := (show HasSum _ _ from hh.sub hm).mul_left w
    have hg := even_sum r
    have hv (l) : |w*(4*b*wt G t*(gauss G t 1 l*(F l-L l)))| ≤
        (4*η*wt G t)*gauss G t (1/2) l := by
      have hh : gauss G t 1 l = gauss G t (1/2) l * gauss G t (1/2) l := by
        rw [gauss,gauss,← Real.exp_add]
        congr 1
        ring
      rw [hh,show w*(4*b*wt G t*(gauss G t (1/2) l*gauss G t (1/2) l*(F l-L l))) =
        (4*wt G t*gauss G t (1/2) l)*(gauss G t (1/2) l*(w*b*(F l-L l))) by ring,
        abs_mul,abs_mul (gauss _ _ _ _),
        abs_of_pos (show 0 < gauss G t (1/2) l from Real.exp_pos _),
        abs_of_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) ht)
          (show 0 < gauss G t (1/2) l from Real.exp_pos _))]
      exact (mul_le_mul_of_nonneg_left (h l)
        (mul_nonneg (by positivity) (show 0 ≤ gauss G t (1/2) l from (Real.exp_pos _).le))).trans_eq (by ring)
    rw [← hu.tsum_eq,← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hu.summable.norm).trans
      ((hu.summable.norm.tsum_le_tsum (fun l => by rw [Real.norm_eq_abs]; exact hv l) (hg.1.mul_left (4*η*wt G t))).trans ?_)
    rw [tsum_mul_left,mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left hg.2 hη]

  have hy : |w*(4*b*M-4*b*κ*treesRaw G k t)| ≤ 3456000*|b| *d^2 := by
    rw [show w*(4*b*M-4*b*κ*treesRaw G k t) =
      w*(4*b*(M-κ*treesRaw G k t)) by ring,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hw).trans
    rw [abs_mul,abs_mul (4:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact (mul_le_mul_of_nonneg_left he.error (by positivity : 0 ≤ 4*|b|)).trans_eq (by ring)
  rw [show w*(X-2*b*κ*treesRaw G k t) =
    (w*(2*X-4*b*M)+w*(4*b*M-4*b*κ*treesRaw G k t))/2 by ring,abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add hx hy)) zero_le_two).trans_eq
    (by ring)

end FourPoint
end Critical.TwoLoop.Physical.Character

