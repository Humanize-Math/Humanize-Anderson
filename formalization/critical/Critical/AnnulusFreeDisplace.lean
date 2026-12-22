import Critical.AnnulusFreeAssembly

/-! Replacing the two physical test values by their common cell centre.
The shifts of the two arguments can be chosen independently and need
not be lattice shifts. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularCostShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

namespace Weight
variable {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)

omit [NeZero n] in
theorem row_offset (x y : UnitTorus) (u : UnitTorusL2) :
    row (n:=n) hr (x+y) u - row hr x u = row hr x (shift y u) := by
  ext i
  have he : tile (x+y) i = y + tile x i := by rw [tile,tile]; abel
  rw [Pi.sub_apply,row,row,row,he,sampler,sampler,← physicalHeatVector_translate,
    tr_inner,shift,inner_sub_right]

theorem diff_columns :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n : ℕ} [NeZero n] {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
      (h : 2*t ≤ r^2) (hu : r^2 ≤ 1) (a : HeatSymbol), 1/(n:ℝ) ≤ r →
      ∀ x y z : UnitTorus, Data ((1/(n:ℝ))^2/r^2)
        ((fun i : Cell n => profile hr ht h hu a y (tile (x+z) i)) -
          fun i => profile hr ht h hu a y (tile x i)) (D*(‖z‖/r)) := by
  obtain ⟨B,hB,hb⟩ := sample_bound
  obtain ⟨C,hC,hc⟩ := column_bound
  refine ⟨B*128*C,by positivity,?_⟩
  intro n _ r t hr ht h hu a hn x y z
  let V := inbound hr ht h hu a y
  let U := smooth hr (smooth hr V)
  change Data _ (row (n:=n) hr (x+z) U - row hr x U) _
  rw [row_offset,show B*128*C*(‖z‖/r) = B*(128*‖z‖/r*C) by ring]
  refine hb hr (by nlinarith) hn x _ (by positivity) ?_
  have he := (smooth_bound hr V).trans (hc hr ht h hu a y)
  exact (warm_shift hr z (smooth hr V)).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (mul_assoc _ _ _).symm)

end Weight

variable {N θ C : ℝ} {n : ℕ} [NeZero n]

def View.shifted (v : View n N θ) (x : UnitTorus) (y z : UnitTorus × UnitTorus) :=
  Weight.pair v.w (v.beam (x+z.1) y.1) (v.beam (x+z.2) y.2)

open Weight in
theorem View.variation (v : View n N θ) (x : UnitTorus) (y z : UnitTorus × UnitTorus) :
    Cost (v.shifted x y z - v.coeff x y)
      (profile_bound.choose * diff_columns.choose * ((‖z.1‖+‖z.2‖)/v.w)) := by
  let D := profile_bound.choose
  let A := diff_columns.choose
  have hd : 0 ≤ D := profile_bound.choose_spec.1
  have ha : 0 ≤ A := diff_columns.choose_spec.1
  have hw := v.positive
  have hs (b c : UnitTorus) : Controlled v.w (v.beam b c) D :=
    profile_bound.choose_spec.2 v.positive v.active v.spans v.small v.a v.spacing b c
  have hg (b c : UnitTorus) :
      Data ((1/(n:ℝ))^2/v.w^2) (v.beam (x+b) c - v.beam x c) (A*(‖b‖/v.w)) :=
    diff_columns.choose_spec.2 v.positive v.active v.spans v.small v.a v.spacing x c b
  have he : v.shifted x y z - v.coeff x y =
      pair v.w (v.beam (x+z.1) y.1) (v.beam (x+z.2) y.2 - v.beam x y.2) +
      pair v.w (v.beam (x+z.1) y.1 - v.beam x y.1) (v.beam x y.2) := by
    ext i
    simp only [shifted,coeff,pair,entry,Pi.sub_apply,Pi.add_apply,map_sub,Complex.mul_re,
      Complex.sub_re,Complex.sub_im]
    ring
  change Cost _ (D * A * _)
  rw [he,show D*A*((‖z.1‖+‖z.2‖)/v.w) =
    D*(A*(‖z.2‖/v.w)) + (A*(‖z.1‖/v.w))*D by ring]
  exact (product _ (hs _ _).size.bound (hg z.2 y.2).square).add
    (product _ (hg z.1 y.1).bound (hs _ _).size.square) (by positivity) (by positivity)

def Displaces (N θ C : ℝ) :=
  0 < N ∧ 0 ≤ C*Real.log N ∧
  2*Weight.profile_bound.choose*Weight.diff_columns.choose*(C*Real.log N) ≤ allowance N θ

theorem displaces (ht : 0 < θ) (hc : 0 ≤ C) :
    ∀ᶠ N in atTop, Displaces N θ C := by
  let D := 2*Weight.profile_bound.choose*Weight.diff_columns.choose
  have hd : 0 ≤ D := mul_nonneg
    (mul_nonneg (by norm_num) Weight.profile_bound.choose_spec.1) Weight.diff_columns.choose_spec.1
  have hw := (isLittleO_log_rpow_atTop (show 0 < θ/128 by positivity)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ)<1/(D*C+1) by positivity))
  filter_upwards [hw,eventually_gt_atTop (1:ℝ)] with N hf hu
  have hp := zero_lt_one.trans hu
  have hl := Real.log_pos hu
  refine ⟨hp,by positivity,?_⟩
  have h := (div_le_div_iff₀ (by positivity : 0 < N^(θ/128))
    (show 0 < D*C+1 by positivity)).mp hf
  change D*(C*Real.log N) ≤ N^(θ/128)
  linarith only [h,hl]

theorem View.variation_bound (v : View n N θ) (x : UnitTorus) (y z : UnitTorus × UnitTorus)
    (hp : Displaces N θ C) (hz : ‖z.1‖+‖z.2‖ ≤ C*Real.log N/n) :
    Weight.Cost (v.shifted x y z - v.coeff x y) (allowance N θ*(N^θ)⁻¹) := by
  let B := Weight.profile_bound.choose * Weight.diff_columns.choose
  have hb : 0 ≤ B := mul_nonneg Weight.profile_bound.choose_spec.1 Weight.diff_columns.choose_spec.1
  have hw := v.positive
  have hN := hp.1
  have hn : 0 < N^θ := by positivity
  have ha := div_le_div_of_nonneg_right hz hw.le
  rw [div_div] at ha
  have hh := ha.trans (div_le_div_of_nonneg_left hp.2.1 (half_pos hn) v.dilation)
  have he : B*((‖z.1‖+‖z.2‖)/v.w) ≤ allowance N θ*(N^θ)⁻¹ :=
    (mul_le_mul_of_nonneg_left hh hb).trans
      ((le_of_eq (show B*(C*Real.log N/(N^θ/2)) =
        2*Weight.profile_bound.choose*Weight.diff_columns.choose*(C*Real.log N)*(N^θ)⁻¹ by
         dsimp [B]; ring)).trans (mul_le_mul_of_nonneg_right hp.2.2 (by positivity)))
  exact le_trans (v.variation x y z) (pow_le_pow_left₀ (by positivity) he 2)

end Critical.Tangent.FreeSum
