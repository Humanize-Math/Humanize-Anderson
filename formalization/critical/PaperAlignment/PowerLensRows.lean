import PaperAlignment.PowerLensChanges
import Critical.AnnulusFreeClippedMesh
import Critical.AnnulusFreeSlices

noncomputable section

namespace Critical.Tangent.FreeSum
open MeasureTheory FixedMass
open scoped ENNReal FixedMass ComplexConjugate
local instance lensRowsclippedMeshFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 890000
set_option Elab.async false
open private price_variance from Critical.AnnulusFreeClippedMesh
variable {n : ℕ} [NeZero n] {N θ C : ℝ}
local notation "Q" => allowance N θ
local notation "P" => (N^θ)⁻¹

theorem Lens.coeff_high {v : View n N θ} (ℒ : Lens v) (x : UnitTorus) (y : UnitTorus × UnitTorus)
    (hp : Price N θ C) :
    (∑ i, ℒ.coeff x y i ^ 2) ≤ Q ^ 2 ∧
    (∑ i, |ℒ.coeff x y i| ^ 128) ≤ (Q*P) ^ 128 := by
  let D := Weight.profile_bound.choose
  have hb (z : UnitTorus) : Weight.Controlled v.w (ℒ.beam x z) D :=
    ℒ.beam_control x z
  have hd : 8*D^2 ≤ Q := hp.projection
  have hD : D^2 ≤ Q := by linarith only [hd,sq_nonneg D]
  have ht : 0 ≤ Q := (sq_nonneg _).trans hD
  have ha : (∑ i, ℒ.coeff x y i ^ 2) ≤ Q ^ 2 :=
    ((hb y.1).plain (hb y.2)).trans (pow_le_pow_left₀ (sq_nonneg _) hD 2)
  have hn := hp.positive
  have hw := v.positive
  have ht₀ : 0 ≤ P := by positivity
  have ht₁ : P ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hp.growth])
  have hs : (1/(n:ℝ))^2/v.w^2 ≤ 4*P^2 := by
    have h : 1/(n:ℝ)/v.w ≤ 2*P := by
      have hnn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
      rw [← div_eq_mul_inv]
      rw [div_le_div_iff₀ (by positivity) (by positivity),
        div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [v.dilation]
    rw [← div_pow]
    simpa only [mul_pow,show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (by positivity) h 2
  have hmax (i : Cell n) : |ℒ.coeff x y i| ≤ Q*P^2 := by
    unfold Lens.coeff Weight.pair Weight.entry
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/(n:ℝ))^2/v.w^2)]
    have hi := Complex.abs_re_le_norm (conj (ℒ.beam x y.1 i) * ℒ.beam x y.2 i)
    rw [norm_mul,RCLike.norm_conj] at hi
    have hi' := hi.trans (mul_le_mul ((hb y.1).size.bound i) ((hb y.2).size.bound i)
      (norm_nonneg _) Weight.profile_bound.choose_spec.1)
    refine (mul_le_mul hs hi' (abs_nonneg _) (by positivity)).trans ?_
    rw [show 4*P^2*(D*D)=4*D^2*P^2 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd,sq_nonneg D]) (sq_nonneg _)
  refine ⟨ha,?_⟩
  calc
    _ ≤ ∑ i, (Q*P^2)^126*(ℒ.coeff x y i)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [show (128:ℕ)=126+2 by decide,pow_add,sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hmax i) 126)
        (sq_nonneg _)
    _ ≤ (Q*P^2)^126 * Q^2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ha (by positivity)
    _ = Q^128*P^252 := by ring
    _ ≤ Q^128*P^128 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht₀ ht₁ (by decide)) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : Regions UnitTorus μ} {x : UnitTorus} {R : ℝ}
    {Y Z : Cell n → Ω → ℝ}

theorem Row.lensClipped (h : Row r x (C*Real.log N/n) (Q*R/8) Y)
    (k : Row r x (C*Real.log N/n) (Q*R/8) Z)
    (ht : ∀ i, eLpNorm (fun z => Y i z - Z i z) 2 μ ≤ ENNReal.ofReal (P*R))
    {v : View n N θ} (ℒ : Lens v) (y : UnitTorus × UnitTorus) (hp : Price N θ C)
    (hr : 0 ≤ R) (hq : 4096 ≤ Q) (hb : colours (depth N C) ^ 2 ≤ Q)
    (hw : 2*(C*Real.log N/n) ≤ (depth N C:ℝ)/n) :
    Bill μ (linear Finset.univ (ℒ.coeff x y) (fun i z => Y i z - Z i z)) (Q^14*(P*R)/2) := by
  have hl := h.subtract k 1
  simp only [abs_one, one_mul] at hl
  have hn := hp.positive
  have ha : 0 ≤ Q := by linarith
  have hd := ℒ.coeff_high x y hp
  refine ⟨by positivity,Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (hl.centered.measured i),?_⟩
  exact (r.mesh_variance (Nat.pos_of_ne_zero (NeZero.ne _)) hw hl.centered hl.nn
    (by positivity) ht ha (by positivity) _ x hd.1 hd.2 hl.local_meas).trans
    (ENNReal.ofReal_le_ofReal (price_variance hq (by positivity) hr hb))


end Critical.Tangent.FreeSum

namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance lensRowswhirlSlicesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance lensRowswhirlSlicesVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
set_option Elab.async false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {N θ ℓ ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "λ₀" => Measure.real (π₀) (U)
local notation "K" => UnitTorusOperator
variable {v : View n N θ} {F G : Ω → K}
  {Y Y' : S → Cell n → Ω → ℝ} {Z Z' : Cell n → Ω → ℝ}

theorem Lens.shifted_continuous {v : View n N θ} (ℒ : Lens v) (x : UnitTorus) (y : S) (i : Cell n) :
    Continuous (fun t => ℒ.shifted x y t i - ℒ.coeff x y i) := by
  simp_rw [Lens.shifted_value]
  exact (continuous_const.mul (Complex.continuous_re.comp
    ((ℒ.window_cont y).comp (continuous_id.add continuous_const)))).sub continuous_const

theorem Slices.lensDisplaced (a : Slices μ v x ℓ ε F Y Z) (b : Slices μ v x ℓ ε G Y' Z') (ℒ : Lens v)
    (y : S) : Measurable (fun p : (S) × Ω => ∑ i,
      ℒ.displacementError x y (F p.2 + G p.2) i p.1) := by
  apply Finset.measurable_sum
  intro i _
  simp only [Lens.displacementError,View.localValue_add]
  exact ((ℒ.shifted_continuous x y i).measurable.comp measurable_fst).mul
    ((a.measured i).add (b.measured i))

theorem Slices.lensChanged (a : Slices μ v x ℓ ε F Y Z) (b : Slices μ v x ℓ ε G Y' Z') (ℒ : Lens v)
    (y : S) : Measurable (fun p : (S) × Ω =>
        ∑ i, (ℒ.shifted x y p.1 i - ℒ.coeff x y i) * (Y p.1 i p.2 + Y' p.1 i p.2)) := by
  exact Finset.measurable_sum _ fun i _ =>
    ((ℒ.shifted_continuous x y i).measurable.comp measurable_fst).mul ((a.joint i).add (b.joint i))

theorem Slices.lensIntegrable (a : Slices μ v x ℓ ε F Y Z) (b : Slices μ v x ℓ ε G Y' Z') (ℒ : Lens v)
    (y : S) (z : Ω) : IntegrableOn (fun t =>
        ∑ i, (ℒ.shifted x y t i - ℒ.coeff x y i) * (Y t i z + Y' t i z)) (U) (π₀) := by
  refine integrable_finset_sum _ (fun i _ => ?_)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (ℒ.shifted_continuous x y i).continuousOn
  exact ((a.integrable i z).add (b.integrable i z)).bdd_mul
    (ℒ.shifted_continuous x y i).aestronglyMeasurable ⟨C,fun x => hC x (Set.mem_univ _)⟩

end Critical.Tangent.FreeSum

end
