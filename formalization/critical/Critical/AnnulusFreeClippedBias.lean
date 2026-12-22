import Critical.AnnulusFreeClippedMesh
import Critical.AnnulusFreeCoordinate

/-! Sharing the annular error budget between the endpoint displacement
and the weighted correction for clipping. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass
local instance whirlClipBiasFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlClipBiasVolume :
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

theorem ShiftRows.half_price (u : ShiftRows r x N θ C R n) (v : View n N θ)
    (y : UnitTorus × UnitTorus) (h : Displaces N θ C) (hq : 4096 ≤ Q) (hr : 0 ≤ R) :
    Bill μ (u.change v y) (Q^14*(P*R)/2) := by
  have hn := h.1
  have hp : 0 ≤ P := by positivity
  have ha : 0 ≤ Q := by linarith
  refine (u.centering.linear_bill u.range (show 0 ≤ Q*P by positivity)
    _ (v.variation_bound x y _ h u.distance)).mono ?_
  calc
    _ = colours u.coloursAt*u.B * (16*(Q*P)) := by ring
    _ ≤ (Q^12*R)*(16*(Q*P)) := mul_le_mul_of_nonneg_right u.charge (by positivity)
    _ = 16*(Q^13*(P*R)) := by ring
    _ ≤ Q/2*(Q^13*(P*R)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Q^14*(P*R)/2 := by ring

theorem Bias.half_price (b : Bias r x N θ C R ℓ n) (v : View n N θ) (y : S)
    (hd : Displaces N θ C) (hq : 4096 ≤ Q) (hr : 0 ≤ R)
    (hm : Measurable (Function.uncurry (b.point v y))) :
    Bill μ (b.average v y) (Q^14*(P*R)/2) := by
  have hn := hd.1
  unfold average
  refine average_scaled (Y:=b.point v y) (patch_meas _ _ _) hm
    (by unfold allowance; positivity) ?_
  intro a ha
  simp_rw [b.point_eq v y a ha]
  refine (((((b.left a).half_price v y hd hq hr).add
     ((b.right a).half_price v y hd hq hr)).scale (1/2)).mono ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact le_of_eq (by ring)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} {ν : Measure Ω}
    {v : View n N θ} {F G : Ω → UnitTorusOperator} {η d₀ : ℝ}
    {b : Response ν n E} {Z : Cell n → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem Response.both_uncut (Y : Cell n → Ω → ℝ) (hm : 4*L ≤ n)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (y : S)
    (ha : ∀ i, Bill μ (fun z => v.cellMean ℓ x (F z) i - Y i z) ε)
    (hb : ∀ i, Bill μ (fun z => v.cellMean ℓ x (G z) i -
      b.D i z (whirl hm b.Y Z b.basis b.primitive d₀ z)) η) :
    Bill μ (fun z => (∑ i, v.coeff x y i * v.cellMean ℓ x (F z + G z) i) -
      (reads hm b.Y Z b.basis b.primitive b.D (v.coeff x y) d₀ z +
        linear Finset.univ (v.coeff x y) (fun i z => Y i z - b.Y i z) z))
      (v.envelope * (ε+η)) := by
  simp only [View.cellMean_add,reads,linear,← Finset.sum_add_distrib,← mul_add,
    ← Finset.sum_sub_distrib,← mul_sub]
  refine weighted_bill _ _ (v.coeff_absolute x y) (add_nonneg hε hη) ?_
  intro i
  simp only [show ∀ a b c : ℝ, a+b+(c-a) = c+b from fun _ _ _ => by ring,add_sub_add_comm]
  exact (ha i).add (hb i)

end
end Critical.Tangent.FreeSum
