import Critical.AnnulusFreeProfilePair
import Critical.AnnulusFreeWindow

/-! The slowly growing allowance absorbs both the local centre change
and the longer, symmetrized annular step. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory RealAxis Filter Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularMeshPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {N θ C r D : ℝ} {n L : ℕ} [NeZero n] {x y : Cell n → ℂ}

structure Affordable (N θ C D : ℝ) : Prop where
  positive : 0 < N
  growth : 4 ≤ N^θ
  radius : 0 ≤ C*Real.log N
  projection : 8*D^2 ≤ allowance N θ
  near : 4*D^2*(C*Real.log N) ≤ allowance N θ

theorem affordable (D : ℝ) (ht : 0 < θ) (hc : 0 ≤ C) :
    ∀ᶠ N in atTop, Affordable N θ C D := by
  have hw := (isLittleO_log_rpow_atTop (show 0 < θ/128 by positivity)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ)<1/(4*D^2*C+1) by positivity))
  filter_upwards [hw,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 4),
    (tendsto_rpow_atTop (show 0 < θ/128 by positivity)).eventually
      (eventually_ge_atTop (8*D^2))] with N hf hu hn ha
  have hp := zero_lt_one.trans hu
  have hl := Real.log_pos hu
  refine ⟨hp,hn,by positivity,ha,?_⟩
  have h := (div_le_div_iff₀ (by positivity : 0 < N^(θ/128))
    (show 0 < 4*D^2*C+1 by positivity)).mp hf
  unfold allowance
  linarith only [h,hl]

variable {hm : 4*L ≤ n}
local notation "Q" => allowance N θ
local notation "P" => (N^θ)⁻¹

omit [NeZero n] in
theorem one_step (h : Affordable N θ C D) (hr : 0 < r)
    (hh : N^θ/2 ≤ (n:ℝ)*r) {a : Cell n}
    (ha : ‖unitScreeningGridCentre n a‖ ≤ C*Real.log N/n) :
    2*D^2*relative r a ≤ Q*P := by
  have hp : 0 < N^θ := by linarith only [h.growth]
  have hs : relative r a ≤ (C*Real.log N)/(N^θ/2) := by
    refine (div_le_div_of_nonneg_right ha hr.le).trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left h.radius (half_pos hp) hh
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [← div_eq_mul_inv]
  exact (le_of_eq (show 2*D^2*((C*Real.log N)/(N^θ/2)) =
      (4*D^2*(C*Real.log N))/N^θ by ring)).trans (div_le_div_of_nonneg_right h.near hp.le)

theorem two_steps (h : Affordable N θ C D) (hr : 0 < r)
    (hh : N^θ/2 ≤ (n:ℝ)*r) (hw : (2:ℝ)*L ≤ N^(θ/2)) (k : Step L) :
    2*D^2*relative r (offset hm k)^2 ≤ Q*P := by
  have hp : 0 < N^θ := by linarith only [h.growth]
  have hs := relative_offset hm hr k
  rw [div_div] at hs
  have hv := hs.trans (div_le_div₀ (Real.rpow_nonneg h.positive.le _) hw (half_pos hp) hh)
  have he : (N^(θ/2)/(N^θ/2))^2 = 4/N^θ := by
    rw [div_pow,← Real.rpow_mul_natCast h.positive.le]
    norm_num
    field_simp; ring
  have hu := (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hr.le) hv 2).trans_eq he
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [← div_eq_mul_inv]
  exact le_trans (le_of_eq (show 2*D^2*(4/N^θ) = (8*D^2)/N^θ by ring))
    (div_le_div_of_nonneg_right h.projection hp.le)

theorem amount (h : Affordable N θ C D) (hr : 0 < r)
    (hh : N^θ/2 ≤ (n:ℝ)*r) (hw : (2:ℝ)*L ≤ N^(θ/2))
    (hd : 0 ≤ D) (hx : Controlled r x D) (hy : Controlled r y D) :
    Cost (pair r x y) Q ∧
    (∀ a, Cost (moved (pair r x y) a) Q) ∧
    (∀ a, ‖unitScreeningGridCentre n a‖ ≤ C*Real.log N/n →
      Cost (moved (pair r x y) a - pair r x y) (Q*P)) ∧
    (∀ k, Cost (fun i => FreeSum.second hm (pair r x y) i k) (Q*P)) := by
  have hQ : D^2 ≤ Q := by linarith only [sq_nonneg D,h.projection]
  have hw' := pow_le_pow_left₀ (sq_nonneg D) hQ 2
  refine ⟨le_trans (hx.plain hy) hw',fun a => le_trans (hx.rows hy a) hw',?_,?_⟩
  · intro a ha
    have hc : 0 ≤ relative r a := div_nonneg (norm_nonneg _) hr.le
    exact le_trans (hx.first_difference hy hr hd a)
      (pow_le_pow_left₀ (by positivity) (one_step h hr hh ha) 2)
  · intro k
    exact le_trans (hx.curvature hy hd hm k)
      (pow_le_pow_left₀ (by positivity) (two_steps h hr hh hw k) 2)

end Critical.Tangent.FreeSum.Weight
