import Critical.AnnulusFreeWindow

/-! A local approximation with physical row and fluctuation scales.
The two calibration identities and the first and second differences
of the deterministic weight are kept separate from localization. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularCostTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω α : Type*} [Fintype α] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : Regions UnitTorus μ} {x : UnitTorus}
  {n L : ℕ} [NeZero n] {N θ C R g m : ℝ} {hm : 4*L ≤ n}

local notation "Q" => allowance N θ
local notation "P" => (N^θ)⁻¹
local notation "W" => C*Real.log N/n

structure Trial (r : Regions UnitTorus μ) (α : Type*) [Fintype α] (x : UnitTorus)
    (N θ C R g m : ℝ) (hm : 4*L ≤ n) where
  Y : Cell n → Ω → ℝ
  Z : Cell n → Ω → ℝ
  G : α → Cell n → Ω → ℝ
  H : α → Cell n → Ω → ℝ
  d : α → ℝ
  e : α → ℝ
  d₀ : ℝ
  f : Cell n → ℝ
  w : α → Cell n → ℝ
  count : (Fintype.card α:ℝ) ≤ allowance N θ
  signal : Row r x (C*Real.log N/n) (allowance N θ*R) Y
  noise : Row r x (C*Real.log N/n) (allowance N θ) Z
  direct : ∀ a, Row r x (C*Real.log N/n) (allowance N θ*g) (G a)
  conj : ∀ a, Row r x (C*Real.log N/n) (allowance N θ*(R*g)) (H a)
  energy : (∑ i, f i ^ 2) ≤ allowance N θ ^ 2
  rows : ∀ a, (∑ i, w a i ^ 2) ≤ allowance N θ ^ 2
  first : ∀ a, (∑ i, (w a - f) i ^ 2) ≤ (allowance N θ*(N^θ)⁻¹)^2
  curvature : ∀ k, (∑ i, second hm f i k ^ 2) ≤ (allowance N θ*(N^θ)⁻¹)^2
  mass : ∑ a, d a = d₀
  covariance : ∑ a, e a = m/2
  slope : g/8 ≤ |d₀|
  dsmall : ∀ a, |d a| ≤ allowance N θ*g
  esmall : ∀ a, |e a| ≤ allowance N θ*(R*g)

namespace Trial

variable (u : Trial r α x N θ C R g m hm)

def read (z : Ω) : ℝ :=
  linear Finset.univ u.f u.Y z + u.d₀⁻¹ * changes hm u.w u.Y u.Z u.G u.H u.d u.e z

theorem estimate (hl : Clearance N θ C n L) (hr : 0 ≤ R) (hg : 0 < g)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k)) :
    Bill μ u.read ((N^θ)^(1/8:ℝ) * (P*R + |m|/g)) := by
  have hn := hl.positive
  have hq : 0 ≤ Q := le_trans (by norm_num) hl.large
  have hp : 0 ≤ P := by positivity
  have hd : u.d₀ ≠ 0 := abs_pos.mp ((div_pos hg (by norm_num : (0:ℝ)<8)).trans_le u.slope)
  rw [← allowance_power hn]
  exact (freecenter u.signal u.noise u.direct u.conj hm hl.annular hl.width hl.small
    hl.distance hs (mul_nonneg hq hp) hq (mul_nonneg hq hp)
    u.f u.w u.energy u.first u.rows u.curvature hd u.mass u.covariance).mono
      (delivery_bound hl.large hp hr hg hl.palette hl.tile hl.price u.count u.slope
        u.dsmall u.esmall)

end Trial
end Critical.Tangent.FreeSum
