import Critical.AnnulusFreeScaleLaw
import Critical.AnnulusFreeAbsolute

/-! Local endpoint replacement, allowing different ranges of dependence
for the original field and the noise transport. The two centered rows
are normalized by the volume of the actual integration patch. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass
local instance whirlDensityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlDensityVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : Regions UnitTorus μ} {x : UnitTorus}
  {n : ℕ} [NeZero n] {N θ C R ℓ ε : ℝ}
local notation "Q" => allowance N θ
local notation "P" => (N^θ)⁻¹
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "λ₀" => Measure.real (π₀) (U)

structure Bias (r : Regions UnitTorus μ) (x : UnitTorus)
    (N θ C R ℓ : ℝ) (n : ℕ) [NeZero n] where
  left : S → ShiftRows r x N θ C R n
  right : S → ShiftRows r x N θ C R n
  pos : 0 < (π₀).real (patch (1/(n:ℝ)) ℓ 0)
  first : ∀ a ∈ patch (1/(n:ℝ)) ℓ 0, (left a).z = a
  second : ∀ a ∈ patch (1/(n:ℝ)) ℓ 0, (right a).z = a

namespace Bias
variable (b : Bias r x N θ C R ℓ n) (v : View n N θ) (y : S)

def kernel (a : S) (i : Cell n) (z : Ω) : ℝ :=
  (λ₀)⁻¹ * ((1/2) * ((b.left a).Y i z + (b.right a).Y i z))

def point (a : S) (z : Ω) :=
  ∑ i, (v.shifted x y a i - v.coeff x y i) * b.kernel a i z

def average (z : Ω) := ∫ a in U, b.point v y a z ∂π₀

omit [IsProbabilityMeasure μ] in
theorem point_eq (a : S) (ha : a ∈ U) (z : Ω) :
    (λ₀) * b.point v y a z =
      (1/2) * ((b.left a).change v y z + (b.right a).change v y z) := by
  simp only [point,kernel,ShiftRows.change,linear,b.first a ha,b.second a ha,
    Pi.sub_apply,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn := b.pos.ne'
  field_simp
  ring

theorem price (hd : Displaces N θ C) (hq : 4096 ≤ Q) (hr : 0 ≤ R)
    (hm : Measurable (Function.uncurry (b.point v y))) :
    Bill μ (b.average v y) (Q^14*(P*R)) := by
  have hn := hd.1
  unfold average
  refine average_scaled (Y:=b.point v y) (patch_meas _ _ _) hm
    (by unfold allowance; positivity) ?_
  intro a ha
  simp_rw [b.point_eq v y a ha]
  refine (((((b.left a).price v y hd hq hr).add
     ((b.right a).price v y hd hq hr)).scale (1/2)).mono ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact le_of_eq (by ring)

theorem difference {s : Set Ω} (T : Ω → UnitTorusOperator)
    (he : 0 ≤ ε) (hf : Measurable (Function.uncurry (b.point v y)))
    (hm : Measurable (fun p : (S) × Ω => ∑ i, v.displacementError x y (T p.2) i p.1))
    (hi : ∀ z, IntegrableOn (fun a => b.point v y a z) (U) (π₀))
    (hp : ∀ a ∈ U, ∀ i, Bill (μ.restrict s) (fun z =>
        (λ₀) * (v.localValue x (T z) i a - b.kernel a i z)) ε) :
    Bill (μ.restrict s) (fun z => v.change ℓ x y (T z) - b.average v y z)
      (2*v.envelope*ε) := by
  let F (a : S) (z : Ω) :=
    (∑ i, v.displacementError x y (T z) i a) - b.point v y a z
  have heq : (fun z => v.change ℓ x y (T z) - b.average v y z) =
      fun z => ∫ a in U, F a z ∂π₀ := by
    funext z
    unfold F
    rw [integral_sub _ (hi z)]
    · rfl
    exact integrable_finset_sum _ fun i _ =>
      ((v.distortion_cont x y (T z) i).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
  rw [heq]
  refine average_scaled (Y:=F) (patch_meas _ _ _) (hm.sub hf)
    (mul_nonneg (mul_nonneg (by norm_num) v.envelope_nn) he) ?_
  intro a ha
  have eq (z : Ω) : (λ₀) * F a z =
      ∑ i, (v.shifted x y a i - v.coeff x y i) *
         ((λ₀)*(v.localValue x (T z) i a - b.kernel a i z)) := by
    simp only [F,point,View.displacementError,← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [eq]
  exact weighted_bill _ _ (v.shift_absolute x y a) he (hp a ha)

end Bias
end Critical.Tangent.FreeSum
