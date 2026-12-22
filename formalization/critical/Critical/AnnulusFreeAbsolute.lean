import Critical.AnnulusFreeQuad

/-! Localized rows with exact endpoint tests. Offset averaging is
performed separately from the index of the centre replacement errors. -/
noncomputable section
namespace Critical.Tangent.FreeSum.View
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped InnerProductSpace ENNReal FixedMass ComplexConjugate
local instance annularAbsBeamFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance annularAbsBeamVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {n : ℕ} [NeZero n] {N θ : ℝ} (v : View n N θ)
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "t₀" => 1/(n:ℝ)
local notation "S" => UnitTorus × UnitTorus
local notation "K" => UnitTorusOperator

def envelope (v : View n N θ) := Weight.profile_bound.choose^2 /
  ((1/(n:ℝ))^2/v.w^2)

omit [NeZero n] in
theorem envelope_nn : 0 ≤ v.envelope := by unfold envelope; positivity

theorem pair_absolute (x z : α) (y : S) :
    (∑ i, |Weight.pair v.w (v.beam x y.1) (v.beam z y.2) i|) ≤ v.envelope := by
  let c := (1/(n:ℝ))^2/v.w^2
  have hc : 0 < c := by
    have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    have hw := v.positive
    unfold c
    positivity
  let a := v.beam x y.1
  let b := v.beam z y.2
  let D := Weight.profile_bound.choose
  have ha : Weight.Controlled v.w a D :=
    Weight.profile_bound.choose_spec.2 v.positive v.active v.spans v.small v.a v.spacing x y.1
  have hb : Weight.Controlled v.w b D :=
    Weight.profile_bound.choose_spec.2 v.positive v.active v.spans v.small v.a v.spacing z y.2
  change (∑ i, |Weight.entry c a b i|) ≤ D^2/c
  rw [le_div_iff₀ hc,Finset.sum_mul]
  have hs : (∑ i, (c*‖a i‖)*(c*‖b i‖)) ≤ D^2 := by
    refine le_of_sq_le_sq ?_ (sq_nonneg _)
    rw [sq (D^2)]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => c*‖a i‖)
      (fun i => c*‖b i‖)).trans (mul_le_mul ha.size.square hb.size.square
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  refine le_trans (Finset.sum_le_sum ?_) hs
  intro i _
  have he := Complex.abs_re_le_norm (conj (a i) * b i)
  rw [norm_mul,RCLike.norm_conj] at he
  rw [Weight.entry,abs_mul,abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc.le) hc.le).trans_eq
    (by ring)

theorem coeff_absolute (x : α) (y : S) :
    (∑ i, |v.coeff x y i|) ≤ v.envelope :=
  v.pair_absolute x x y

theorem shift_absolute (x : α) (y z : S) :
    (∑ i, |v.shifted x y z i - v.coeff x y i|) ≤ 2*v.envelope := by
  refine le_trans (Finset.sum_le_sum (fun i _ => abs_sub _ _)) ?_
  rw [Finset.sum_add_distrib,two_mul]
  exact add_le_add (v.pair_absolute _ _ y) (v.coeff_absolute x y)

theorem polynomial {C : ℝ} (h : Price N θ C) (hu : (n:ℝ)*v.w ≤ 2*N^θ) :
    v.envelope ≤ allowance N θ*(N^θ)^2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hw := v.positive
  have hp := h.positive
  rw [envelope,show Weight.profile_bound.choose^2 / ((1/(n:ℝ))^2/v.w^2) =
    Weight.profile_bound.choose^2 * ((n:ℝ)*v.w)^2 by field_simp; ring_nf; exact Or.inl trivial]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2)
    (sq_nonneg _)).trans ?_
  rw [mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [h.projection,sq_nonneg Weight.profile_bound.choose]

end Critical.Tangent.FreeSum.View
