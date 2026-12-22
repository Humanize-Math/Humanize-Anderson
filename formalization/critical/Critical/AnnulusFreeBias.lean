import Critical.AnnulusFreeDisplace

/-! Localized errors incurred by replacing the two endpoints by their
grid centres. A wider dependence radius can be paid by a smaller
pointwise moment for the motion term. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter
open scoped ENNReal FixedMass
local instance annularCostBiasFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : Regions UnitTorus μ} {x : UnitTorus}
  {n L : ℕ} [NeZero n] {N θ C R g m : ℝ} {hm : 4*L ≤ n}
  {α : Type*} [Fintype α]
local notation "Q" => allowance N θ
local notation "P" => (N^θ)⁻¹
local notation "W" => C*Real.log N/n

structure ShiftRows (r : Regions UnitTorus μ) (x : UnitTorus)
    (N θ C R : ℝ) (n : ℕ) [NeZero n] where
  Y : Cell n → Ω → ℝ
  B : ℝ
  width : ℝ
  coloursAt : ℕ
  z : UnitTorus × UnitTorus
  distance : ‖z.1‖+‖z.2‖ ≤ C*Real.log N/n
  centering : Row r x width B Y
  range : 2*width ≤ (coloursAt:ℝ)/n
  charge : colours coloursAt * B ≤ allowance N θ ^ 12 * R

def ShiftRows.change (u : ShiftRows r x N θ C R n) (v : View n N θ)
    (y : UnitTorus × UnitTorus) :=
  linear Finset.univ (v.shifted x y u.z - v.coeff x y) u.Y

theorem ShiftRows.price (u : ShiftRows r x N θ C R n) (v : View n N θ)
    (y : UnitTorus × UnitTorus) (h : Displaces N θ C) (hq : 4096 ≤ Q) (hr : 0 ≤ R) :
    Bill μ (u.change v y) (Q^14*(P*R)) := by
  have hn := h.1
  have hp : 0 ≤ P := by positivity
  have ha : 0 ≤ Q := by linarith
  refine (u.centering.linear_bill u.range (show 0 ≤ Q*P by positivity)
    _ (v.variation_bound x y _ h u.distance)).mono ?_
  calc
    _ = colours u.coloursAt*u.B * (16*(Q*P)) := by ring
    _ ≤ (Q^12*R)*(16*(Q*P)) := mul_le_mul_of_nonneg_right u.charge (by positivity)
    _ = 16*(Q^13*(P*R)) := by ring
    _ ≤ Q*(Q^13*(P*R)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Q^14*(P*R) := by ring

theorem Trial.with_bias (u : Trial r α x N θ C R g m hm)
    (hl : Clearance N θ C n L) (hr : 0 ≤ R) (hg : 0 < g)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    {Z : Ω → ℝ} (hz : Bill μ Z (Q^14*(P*R))) :
    Bill μ (fun z => u.read z + Z z) ((N^θ)^(1/8:ℝ) * (P*R + |m|/g)) := by
  have hn := hl.positive
  have hq : 0 ≤ Q := le_trans (by norm_num) hl.large
  have hp : 0 ≤ P := by positivity
  have hd : u.d₀ ≠ 0 := abs_pos.mp ((div_pos hg (by norm_num : (0:ℝ)<8)).trans_le u.slope)
  rw [← allowance_power hn]
  exact ((freecenter u.signal u.noise u.direct u.conj hm hl.annular hl.width hl.small
    hl.distance hs (mul_nonneg hq hp) hq (mul_nonneg hq hp)
    u.f u.w u.energy u.first u.rows u.curvature hd u.mass u.covariance).add hz).mono
      (le_sub_iff_add_le.mp (delivery_reserve hl.large hp hr hg hl.palette hl.tile
        hl.price u.count u.slope u.dsmall u.esmall))

def shifted_mean (ν : Measure Γ) (u : Γ → ShiftRows r x N θ C R n)
    (v : View n N θ) (y : UnitTorus × UnitTorus) (z : Ω) :=
  ∫ t, (u t).change v y z ∂ν

theorem Localized.with_bias (a : Localized r α x N θ C R g m n)
    (hm : 4*L ≤ n) (v : View n N θ) (y : UnitTorus × UnitTorus)
    (hp : Price N θ C) (hw : (2:ℝ)*L ≤ N^(θ/2)) (h : Displaces N θ C)
    (hl : Clearance N θ C n L) (hr : 0 ≤ R) (hg : 0 < g)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    (ν : Measure Γ) [IsProbabilityMeasure ν] (u : Γ → ShiftRows r x N θ C R n)
    (hu : Measurable (fun p : Γ × Ω => (u p.1).change v y p.2)) :
    Bill μ (fun z => a.read hm v y z + shifted_mean ν u v y z)
      ((N^θ)^(1/8:ℝ) * (P*R + |m|/g)) := by
  have hn := hl.positive
  refine (a.install hm v y hp hw).with_bias hl hr hg hs ?_
  exact average_bill (Y:=fun t => (u t).change v y) hu
    (by unfold allowance; positivity) (fun t => ((u t).price v y h hl.large hr).bound)

end Critical.Tangent.FreeSum
