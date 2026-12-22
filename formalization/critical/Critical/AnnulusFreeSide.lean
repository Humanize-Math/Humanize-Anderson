import Critical.AnnulusFreeSight

/-! The second displaced row from the actual response to the
annular displacement. Neither its centering nor its moment is an input. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Response
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance whirlSideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {E Ω α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n L : ℕ} [NeZero n] [Fintype α]
    {r : Regions UnitTorus μ} {x : UnitTorus} {N θ C R g d₀ : ℝ}
    {a : α → Cell n} {b : Response μ n E} {Z : Cell n → Ω → ℝ}
    {A : Cell n → Ω → E →L[ℝ] ℝ}

local notation "Q" => allowance N θ
local notation "W" => C*Real.log N/n

structure Side (d : b.Ready r x N θ C R g a Z)
    (A : Cell n → Ω → E →L[ℝ] ℝ) where
  I : Cell n → Finset (Cell n)
  few : ∀ k, ((I k).card:ℝ) ≤ allowance N θ
  near : ∀ k, ∀ i ∈ I k, dist (tile x i) (tile x k) ≤ C*Real.log N/n
  off : ∀ z k i, i ∉ I k → A k z (b.basis i) = 0 ∧ A k z (b.primitive i z) = 0
  deriv : ∀ k, ∀ᵐ z ∂μ, ‖A k z‖ ≤ d.K*g
  md : ∀ k, ∀ i ∈ I k, Measurable (fun z => A k z (b.basis i))
  mc : ∀ k, ∀ i ∈ I k, Measurable (fun z => A k z (b.primitive i z))
  ld : ∀ k, ∀ i ∈ I k, Measurable[r.info (closedBall (tile x i) (C*Real.log N/n))]
    (fun z => A k z (b.basis i))
  lc : ∀ k, ∀ i ∈ I k, Measurable[r.info (closedBall (tile x i) (C*Real.log N/n))]
    (fun z => A k z (b.primitive i z))

namespace Side
variable {d : b.Ready r x N θ C R g a Z} (f : Side d A)

include f in
theorem direct : Actions r x (W) (Q*g) f.I (fun k i z => A k z (b.basis i)) := by
  have hh := zero_lt_one.trans_le d.pos
  have he := d.positive
  have hc : d.K ≤ Q := by nlinarith only [d.pos,d.room]
  have hq := hh.le.trans hc
  refine ⟨by positivity,?_,f.ld⟩
  intro k i hi
  have h₀ : Bill μ (fun _ => ‖b.basis i‖) 1 :=
    (bill_const _).mono (by rw [abs_of_nonneg (norm_nonneg _)]; exact d.unit _)
  exact (Bill.pair (D:=A k) (Y:=fun _ => b.basis i) (f.md k i hi) (by positivity)
    (f.deriv k) h₀).mono (by rw [mul_one]; exact mul_le_mul_of_nonneg_right hc he.le)

omit [IsProbabilityMeasure μ] in
include f in
theorem coupled (hr : 0 ≤ R) :
    Actions r x (W) (Q*(R*g)) f.I (fun k i z => A k z (b.primitive i z)) := by
  have hh := zero_lt_one.trans_le d.pos
  have he := d.positive
  have hc : d.K^2 ≤ Q := by nlinarith only [d.room,sq_nonneg d.K]
  have hq := (sq_nonneg _).trans hc
  refine ⟨by positivity,?_,f.lc⟩
  intro k i hi
  refine (Bill.pair (D:=A k) (Y:=b.primitive i) (f.mc k i hi) (by positivity)
    (f.deriv k) (d.primitive i)).mono ?_
  rw [show d.K*g*(d.K*R) = d.K^2*(R*g) by ring]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

include f in
theorem row (hm : 4*L ≤ n) (hl : Clearance N θ C n L) (hr : 0 ≤ R)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    (hu : ∀ (i : Cell n) k, dist (tile x i) (tile x i + displacement n (L:=L) k) ≤ 2*(L:ℝ)/n)
    (d₀ : ℝ) :
    Row r x (4*(L:ℝ)/n) (sightCost Q R g (colours (depth N C)) d₀ L)
      (fun i z => A i z (whirl hm b.Y Z b.basis b.primitive d₀ z)) := by
  let G (k i : Cell n) (z : Ω) := A k z (b.basis i)
  let H (k i : Cell n) (z : Ω) := A k z (b.primitive i z)
  have he :
      (fun k z => A k z (whirl hm b.Y Z b.basis b.primitive d₀ z)) =
      (fun k z => d₀⁻¹*(innerSum hm f.I H Z k z - innerSum hm f.I G b.Y k z)) := by
    funext k z
    rw [whirl_local hm b.Y Z b.basis b.primitive d₀ z (f.off z k)]
    simp only [G,H,innerSum,smul_eq_mul,Finset.sum_sub_distrib,
      mul_comm (shell hm Z _ _),mul_comm (shell hm b.Y _ _)]
  rw [he]
  exact ((f.coupled hr).rows d.noise hm hl.annular hl.width hl.distance hl.separation
    hs hu f.near f.few).subtract (f.direct.rows d.signal hm hl.annular hl.width
      hl.distance hl.separation hs hu f.near f.few) d₀⁻¹

def displaced (hm : 4*L ≤ n) (hl : Clearance N θ C n L) (hr : 0 ≤ R)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    (hu : ∀ (i : Cell n) k, dist (tile x i) (tile x i + displacement n (L:=L) k) ≤ 2*(L:ℝ)/n)
    (hd : g/4 ≤ |d₀|) (z : UnitTorus × UnitTorus) (hz : ‖z.1‖+‖z.2‖ ≤ W) :
    ShiftRows r x N θ C R n :=
  ⟨_,_,4*(L:ℝ)/n,8*L,z,hz,f.row hm hl hr hs hu d₀,
    by push_cast; rw [← mul_div_assoc,← mul_assoc]; norm_num,
    sight_budget hl.large hr d.positive hd (colours_nn _) hl.palette hl.annular⟩

end Side
end Critical.Tangent.FreeSum.Response
