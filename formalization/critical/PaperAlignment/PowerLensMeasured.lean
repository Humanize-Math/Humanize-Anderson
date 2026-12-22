import PaperAlignment.PowerLensPositive
import PaperAlignment.PowerLensResize
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

namespace Aperture
variable {n : ℕ} [NeZero n] {r t : ℝ} (q : Aperture r t) (hr : 0 < r) (ht : 0 < t)
  (h : 2*t ≤ r^2) (hu : r^2 ≤ 1) (a : HeatSymbol)

theorem factor_pos (a : HeatSymbol) {σ : ℝ} (hs : 0 < σ) : 0 < factor σ := by
  obtain ⟨hb,hp,hd⟩ := nominal_positive a
  have h₄ := control.choose_spec.1
  have h₅ := sample_bound.choose_spec.1
  have h₆ := toll_nonneg σ
  unfold factor
  positivity

theorem beam_control (hn : 1/(n:ℝ) ≤ q.σ*r) (x y : UnitTorus) :
    Controlled r (fun i : Cell n => q.beam hr ht h hu a (factor q.σ) y (tile x i))
      profile_bound.choose := by
  let c := factor q.σ
  let u := q.inbound hr ht h hu a c y
  have hs := q.scale hr
  have hx : q.σ*r ≤ 1 := (mul_le_of_le_one_left hr.le q.small).trans (by nlinarith only [hu])
  have hc : 0 ≤ c := factor_nonneg _ q.positive.le
  have hd := mul_nonneg hc (toll_nonneg q.σ)
  have he := control.choose_spec.2 hs hx hn x u hd (q.inbound_norm hr ht h hu a hc y)
  exact he.resize hr q.positive q.small
    (mul_nonneg control.choose_spec.1 hd) (factor_bounds q.positive).2.1

theorem beam_diff (hn : 1/(n:ℝ) ≤ q.σ*r) (x y z : UnitTorus) :
    Data ((1/(n:ℝ))^2/r^2)
      ((fun i : Cell n => q.beam hr ht h hu a (factor q.σ) y (tile (x+z) i)) -
        fun i => q.beam hr ht h hu a (factor q.σ) y (tile x i))
      (diff_columns.choose*(‖z‖/r)) := by
  let c := factor q.σ
  let u := q.inbound hr ht h hu a c y
  have hs := q.scale hr
  have hx : q.σ*r ≤ 1 := (mul_le_of_le_one_left hr.le q.small).trans (by nlinarith only [hu])
  have hc : 0 ≤ c := factor_nonneg _ q.positive.le
  have hd := mul_nonneg hc (toll_nonneg q.σ)
  let v := smooth hs (smooth hs u)
  change Data _ (row (n:=n) hs (x+z) v - row hs x v) _
  rw [row_offset]
  have hv := (smooth_bound hs u).trans (q.inbound_norm hr ht h hu a hc y)
  have he := (warm_shift hs z (smooth hs u)).trans
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  have hcost := mul_nonneg (by positivity : 0 ≤ 128*‖z‖/(q.σ*r)) hd
  refine (sample_bound.choose_spec.2 hs hx hn x _ hcost he).reprice (by positivity)
    (data_radius hr q.positive q.small) (mul_nonneg sample_bound.choose_spec.1 hcost) ?_
  have hσ := q.positive
  calc
    _ = sample_bound.choose*128*(c*toll q.σ)*(‖z‖/(q.σ*r)) := by ring
    _ ≤ diff_columns.choose*q.σ*(‖z‖/(q.σ*r)) :=
      mul_le_mul_of_nonneg_right (factor_bounds q.positive).2.2 (by positivity)
    _ = _ := by field_simp;ring

end Aperture
end Critical.Tangent.FreeSum.Weight
end
