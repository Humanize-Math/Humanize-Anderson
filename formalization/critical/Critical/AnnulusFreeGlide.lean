import Critical.AnnulusFreeSide
import Critical.AnnulusFreeBiasRows

/-! A displaced kernel consists of the ordinary local observation and
the action of its differential on the same annular motion. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Response
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass Classical
local instance whirlGlideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlGlideVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {E Ω α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n L : ℕ} [NeZero n] [Fintype α]
    {r : Regions UnitTorus μ} {x : UnitTorus} {N θ C R g d₀ ℓ : ℝ}
    {a : α → Cell n} {b : Response μ n E} {Z : Cell n → Ω → ℝ}
    {d : b.Ready r x N θ C R g a Z} {hm : 4*L ≤ n}
local notation "Q" => allowance N θ
local notation "W" => C*Real.log N/n
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "λ₀" => Measure.real (π₀) (U)

structure Glide (d : b.Ready r x N θ C R g a Z) (ℓ : ℝ) where
  width : ℓ+1 ≤ C*Real.log N
  positive : 0 < (π₀).real (patch (1/(n:ℝ)) ℓ 0)
  field : S → Cell n → Ω → ℝ
  sensor : S → Cell n → Ω → E →L[ℝ] ℝ
  row : ∀ t, Row r x (C*Real.log N/n) (allowance N θ*R) (field t)
  action : ∀ t, Side d (sensor t)

namespace Glide
variable (h : Glide d ℓ)

def bounded (n : ℕ) (ℓ : ℝ) (t : S) := if t ∈ patch (1/(n:ℝ)) ℓ 0 then t else 0

omit [IsProbabilityMeasure μ] in
include h in
theorem fits (hl : Clearance N θ C n L) (t : S) :
    ‖(bounded n ℓ t).1‖+‖(bounded n ℓ t).2‖ ≤ W := by
  by_cases ht : t ∈ U
  · rw [bounded,if_pos ht]
    have h₁ := ht.1
    have h₂ := ht.2
    have h₃ := dist_triangle t.2 t.1 0
    rw [dist_zero_right] at h₁
    rw [dist_comm t.2 t.1,dist_zero_right,dist_zero_right] at h₃
    have h₄ := div_le_div_of_nonneg_right h.width (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    rw [add_div] at h₄
    rw [← mul_div_assoc,mul_one] at h₂
    linarith
  simp only [bounded,if_neg ht,Prod.fst_zero,Prod.snd_zero,norm_zero,add_zero]
  exact hl.width.le

def left (hl : Clearance N θ C n L) (hr : 0 ≤ R) (t : S) :
    ShiftRows r x N θ C R n :=
  ⟨_,_,_,_,bounded n ℓ t,h.fits hl t,h.row t,hl.distance,by
    have hq : 1 ≤ Q := le_trans (by norm_num) hl.large
    calc
      _ ≤ Q*(Q*R) := mul_le_mul_of_nonneg_right hl.palette (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,← pow_two]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by decide)) hr⟩

def bias (hm : 4*L ≤ n) (hl : Clearance N θ C n L) (hr : 0 ≤ R)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    (hu : ∀ (i : Cell n) k, dist (tile x i) (tile x i + displacement n (L:=L) k) ≤ 2*(L:ℝ)/n)
    (hd : g/4 ≤ |d₀|) : Bias r x N θ C R ℓ n :=
  ⟨h.left hl hr,fun t => (h.action t).displaced hm hl hr hs hu hd _ (h.fits hl t),
    h.positive,fun _ ht => if_pos ht,fun _ ht => if_pos ht⟩

def primary (t : S) (i : Cell n) (z : Ω) : ℝ :=
  (λ₀)⁻¹ * ((1/2) * h.field t i z)

def derivative (t : S) (i : Cell n) (z : Ω) : E →L[ℝ] ℝ :=
  ((λ₀)⁻¹ * (1/2)) • h.sensor t i z

theorem kernel (hm : 4*L ≤ n) (hl : Clearance N θ C n L) (hr : 0 ≤ R)
    (hs : ∀ (i : Cell n) k, 6*(W) ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    (hu : ∀ (i : Cell n) k, dist (tile x i) (tile x i + displacement n (L:=L) k) ≤ 2*(L:ℝ)/n)
    (hd : g/4 ≤ |d₀|) (t : S) (i : Cell n) (z : Ω) :
    (h.bias hm hl hr hs hu hd).kernel t i z =
      h.primary t i z + h.derivative t i z (whirl hm b.Y Z b.basis b.primitive d₀ z) := by
  change (λ₀)⁻¹ * ((1/2) * (h.field t i z + h.sensor t i z
    (whirl hm b.Y Z b.basis b.primitive d₀ z))) = _
  rw [primary,derivative,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

end Glide
end Critical.Tangent.FreeSum.Response
