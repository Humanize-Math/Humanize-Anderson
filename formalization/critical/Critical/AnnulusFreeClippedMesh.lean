import Critical.AnnulusFreeVarianceMesh
import Critical.AnnulusFreeAssembly
import Critical.AnnulusFreeSight

/-! A centred local error with a small variance can still retain its
original 128th moment. The high power of each individual weight pays
for this contribution after summing the independent colours. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory FixedMass
open scoped ENNReal FixedMass ComplexConjugate
local instance clippedMeshFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

private theorem price_variance {b : ℕ} {R P Q : ℝ} (hq : 4096 ≤ Q)
    (hp : 0 ≤ P) (hr : 0 ≤ R) (hb : colours b ^ 2 ≤ Q) :
    colours b ^ 2 * (varianceCost * ((Q*R/8+Q*R/8)*(Q*P)+P*R*Q)) ≤
      Q^14*(P*R)/2 := by
  have hn : 0 ≤ Q := by linarith
  have hc : varianceCost ≤ 127/64*Q^11 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hq 11) (by norm_num : (0:ℝ) ≤ 127/64))
    norm_num [varianceCost]
  have hw : (Q*R/8+Q*R/8)*(Q*P)+P*R*Q ≤ (1/4+1/4096)*Q^2*(P*R) := by
    have hh := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ Q*(P*R))
    linarith only [hh]
  refine le_trans (mul_le_mul hb (mul_le_mul hc hw (by positivity)
    (by positivity)) (mul_nonneg varianceCost_pos.le (by positivity)) hn) ?_
  calc
    _ = (127/64*(1/4+1/4096))*(Q^14*(P*R)) := by ring
    _ ≤ 1/2*(Q^14*(P*R)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

variable {n : ℕ} [NeZero n] {N θ C : ℝ}
local notation "Q" => allowance N θ
local notation "P" => (N^θ)⁻¹

theorem View.coeff_high (v : View n N θ) (x : UnitTorus) (y : UnitTorus × UnitTorus)
    (hp : Price N θ C) :
    (∑ i, v.coeff x y i ^ 2) ≤ Q ^ 2 ∧
    (∑ i, |v.coeff x y i| ^ 128) ≤ (Q*P) ^ 128 := by
  let D := Weight.profile_bound.choose
  have hb (z : UnitTorus) : Weight.Controlled v.w (v.beam x z) D :=
    Weight.profile_bound.choose_spec.2 v.positive v.active v.spans v.small v.a v.spacing x z
  have hd : 8*D^2 ≤ Q := hp.projection
  have hD : D^2 ≤ Q := by linarith only [hd,sq_nonneg D]
  have ht : 0 ≤ Q := (sq_nonneg _).trans hD
  have ha : (∑ i, v.coeff x y i ^ 2) ≤ Q ^ 2 :=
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
  have hmax (i : Cell n) : |v.coeff x y i| ≤ Q*P^2 := by
    unfold View.coeff Weight.pair Weight.entry
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/(n:ℝ))^2/v.w^2)]
    have hi := Complex.abs_re_le_norm (conj (v.beam x y.1 i) * v.beam x y.2 i)
    rw [norm_mul,RCLike.norm_conj] at hi
    have hi' := hi.trans (mul_le_mul ((hb y.1).size.bound i) ((hb y.2).size.bound i)
      (norm_nonneg _) Weight.profile_bound.choose_spec.1)
    refine (mul_le_mul hs hi' (abs_nonneg _) (by positivity)).trans ?_
    rw [show 4*P^2*(D*D)=4*D^2*P^2 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd,sq_nonneg D]) (sq_nonneg _)
  refine ⟨ha,?_⟩
  calc
    _ ≤ ∑ i, (Q*P^2)^126*(v.coeff x y i)^2 := by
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

theorem Row.clipped (h : Row r x (C*Real.log N/n) (Q*R/8) Y)
    (k : Row r x (C*Real.log N/n) (Q*R/8) Z)
    (ht : ∀ i, eLpNorm (fun z => Y i z - Z i z) 2 μ ≤ ENNReal.ofReal (P*R))
    (v : View n N θ) (y : UnitTorus × UnitTorus) (hp : Price N θ C)
    (hr : 0 ≤ R) (hq : 4096 ≤ Q) (hb : colours (depth N C) ^ 2 ≤ Q)
    (hw : 2*(C*Real.log N/n) ≤ (depth N C:ℝ)/n) :
    Bill μ (linear Finset.univ (v.coeff x y) (fun i z => Y i z - Z i z)) (Q^14*(P*R)/2) := by
  have hl := h.subtract k 1
  simp only [abs_one, one_mul] at hl
  have hn := hp.positive
  have ha : 0 ≤ Q := by linarith
  have hd := v.coeff_high x y hp
  refine ⟨by positivity,Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (hl.centered.measured i),?_⟩
  exact (r.mesh_variance (Nat.pos_of_ne_zero (NeZero.ne _)) hw hl.centered hl.nn
    (by positivity) ht ha (by positivity) _ x hd.1 hd.2 hl.local_meas).trans
    (ENNReal.ofReal_le_ofReal (price_variance hq (by positivity) hr hb))

end Critical.Tangent.FreeSum
