import PaperAlignment.PowerLensTrial
import Critical.AnnulusFreeBias
import Critical.AnnulusFreeBiasRows
import Critical.AnnulusFreeClippedBias

noncomputable section

namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter
open scoped ENNReal FixedMass
local instance lensChangesannularCostBiasFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
set_option Elab.async false

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : Regions UnitTorus μ} {x : UnitTorus}
  {n L : ℕ} [NeZero n] {N θ C R g m : ℝ} {hm : 4*L ≤ n}
  {α : Type*} [Fintype α]
local notation "Q" => allowance N θ
local notation "P" => (N^θ)⁻¹
local notation "W" => C*Real.log N/n
def ShiftRows.lensChange (u : ShiftRows r x N θ C R n) {v : View n N θ} (ℒ : Lens v)
    (y : UnitTorus × UnitTorus) :=
  linear Finset.univ (ℒ.shifted x y u.z - ℒ.coeff x y) u.Y

end Critical.Tangent.FreeSum

namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass
local instance lensChangeswhirlDensityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance lensChangeswhirlDensityVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
set_option Elab.async false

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
namespace Bias
variable (b : Bias r x N θ C R ℓ n) {v : View n N θ} (ℒ : Lens v) (y : S)

def lensPoint (a : S) (z : Ω) :=
  ∑ i, (ℒ.shifted x y a i - ℒ.coeff x y i) * b.kernel a i z

def lensAverage (z : Ω) := ∫ a in U, b.lensPoint ℒ y a z ∂π₀

omit [IsProbabilityMeasure μ] in
theorem lensPoint_eq (a : S) (ha : a ∈ U) (z : Ω) :
    (λ₀) * b.lensPoint ℒ y a z =
      (1/2) * ((b.left a).lensChange ℒ y z + (b.right a).lensChange ℒ y z) := by
  simp only [lensPoint,kernel,ShiftRows.lensChange,linear,b.first a ha,b.second a ha,
    Pi.sub_apply,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn := b.pos.ne'
  field_simp
  ring

theorem lensDifference {s : Set Ω} (T : Ω → UnitTorusOperator)
    (he : 0 ≤ ε) (hf : Measurable (Function.uncurry (b.lensPoint ℒ y)))
    (hm : Measurable (fun p : (S) × Ω => ∑ i, ℒ.displacementError x y (T p.2) i p.1))
    (hi : ∀ z, IntegrableOn (fun a => b.lensPoint ℒ y a z) (U) (π₀))
    (hp : ∀ a ∈ U, ∀ i, Bill (μ.restrict s) (fun z =>
        (λ₀) * (v.localValue x (T z) i a - b.kernel a i z)) ε) :
    Bill (μ.restrict s) (fun z => ℒ.change ℓ x y (T z) - b.lensAverage ℒ y z)
      (2*v.envelope*ε) := by
  let F (a : S) (z : Ω) :=
    (∑ i, ℒ.displacementError x y (T z) i a) - b.lensPoint ℒ y a z
  have heq : (fun z => ℒ.change ℓ x y (T z) - b.lensAverage ℒ y z) =
      fun z => ∫ a in U, F a z ∂π₀ := by
    funext z
    unfold F
    rw [integral_sub _ (hi z)]
    · rfl
    exact integrable_finset_sum _ fun i _ =>
      ((ℒ.distortion_cont x y (T z) i).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
  rw [heq]
  refine average_scaled (Y:=F) (patch_meas _ _ _) (hm.sub hf)
    (mul_nonneg (mul_nonneg (by norm_num) v.envelope_nn) he) ?_
  intro a ha
  have eq (z : Ω) : (λ₀) * F a z =
      ∑ i, (ℒ.shifted x y a i - ℒ.coeff x y i) *
         ((λ₀)*(v.localValue x (T z) i a - b.kernel a i z)) := by
    simp only [F,lensPoint,Lens.displacementError,← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [eq]
  exact weighted_bill _ _ (ℒ.shift_absolute x y a) he (hp a ha)

end Bias

end Critical.Tangent.FreeSum

namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass
local instance lensChangeswhirlClipBiasFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance lensChangeswhirlClipBiasVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
set_option Elab.async false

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
theorem ShiftRows.lensHalf (u : ShiftRows r x N θ C R n) {v : View n N θ} (ℒ : Lens v)
    (y : UnitTorus × UnitTorus) (h : Displaces N θ C) (hq : 4096 ≤ Q) (hr : 0 ≤ R) :
    Bill μ (u.lensChange ℒ y) (Q^14*(P*R)/2) := by
  have hn := h.1
  have hp : 0 ≤ P := by positivity
  have ha : 0 ≤ Q := by linarith
  refine (u.centering.linear_bill u.range (show 0 ≤ Q*P by positivity)
    _ (ℒ.variation_bound x y _ h u.distance)).mono ?_
  calc
    _ = colours u.coloursAt*u.B * (16*(Q*P)) := by ring
    _ ≤ (Q^12*R)*(16*(Q*P)) := mul_le_mul_of_nonneg_right u.charge (by positivity)
    _ = 16*(Q^13*(P*R)) := by ring
    _ ≤ Q/2*(Q^13*(P*R)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Q^14*(P*R)/2 := by ring

theorem Bias.lensHalf (b : Bias r x N θ C R ℓ n) {v : View n N θ} (ℒ : Lens v) (y : S)
    (hd : Displaces N θ C) (hq : 4096 ≤ Q) (hr : 0 ≤ R)
    (hm : Measurable (Function.uncurry (b.lensPoint ℒ y))) :
    Bill μ (b.lensAverage ℒ y) (Q^14*(P*R)/2) := by
  have hn := hd.1
  unfold lensAverage
  refine average_scaled (Y:=b.lensPoint ℒ y) (patch_meas _ _ _) hm
    (by unfold allowance; positivity) ?_
  intro a ha
  simp_rw [b.lensPoint_eq ℒ y a ha]
  refine (((((b.left a).lensHalf ℒ y hd hq hr).add
     ((b.right a).lensHalf ℒ y hd hq hr)).scale (1/2)).mono ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact le_of_eq (by ring)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} {ν : Measure Ω}
    {v : View n N θ} {ℒ : Lens v} {F G : Ω → UnitTorusOperator} {η d₀ : ℝ}
    {b : Response ν n E} {Z : Cell n → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem Response.lensBoth (Y : Cell n → Ω → ℝ) (hm : 4*L ≤ n)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (y : S)
    (ha : ∀ i, Bill μ (fun z => v.cellMean ℓ x (F z) i - Y i z) ε)
    (hb : ∀ i, Bill μ (fun z => v.cellMean ℓ x (G z) i -
      b.D i z (whirl hm b.Y Z b.basis b.primitive d₀ z)) η) :
    Bill μ (fun z => (∑ i, ℒ.coeff x y i * v.cellMean ℓ x (F z + G z) i) -
      (reads hm b.Y Z b.basis b.primitive b.D (ℒ.coeff x y) d₀ z +
        linear Finset.univ (ℒ.coeff x y) (fun i z => Y i z - b.Y i z) z))
      (v.envelope * (ε+η)) := by
  simp only [View.cellMean_add,reads,linear,← Finset.sum_add_distrib,← mul_add,
    ← Finset.sum_sub_distrib,← mul_sub]
  refine weighted_bill _ _ (ℒ.coeff_absolute x y) (add_nonneg hε hη) ?_
  intro i
  simp only [show ∀ a b c : ℝ, a+b+(c-a) = c+b from fun _ _ _ => by ring,add_sub_add_comm]
  exact (ha i).add (hb i)

end

end Critical.Tangent.FreeSum

end
