import Critical.AlarmFluxMixSpatial
import Critical.AlarmScaleExponent

/-! Any gain beyond 514 powers of the small parameter pays for the
spatial integral, leaving a term of strictly smaller order than 1/N. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


variable {A B N K E D α x Q : ℝ}

open Mass.Force

private theorem combine {t y X H G : ℝ} (ht : 0 < t) (hx : 0 ≤ X) (hh : X ≤ H)
    (hg : X ≤ G * Real.exp (-(769*y))) :
    X ≤ (t⁻¹*H + t^768*G) * Real.exp (-y) := by
  have he : Real.exp y ≤ t⁻¹ + t^768 * Real.exp (769*y) := by
    by_cases h : Real.exp y ≤ t⁻¹
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    have hh : 1 ≤ t * Real.exp y := by
      rw [← div_le_iff₀' ht,one_div]
      exact (not_le.mp h).le
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have he : Real.exp (769*y) = Real.exp y ^ 768 * Real.exp y := by
      rw [← Real.exp_nat_mul,← Real.exp_add]
      norm_num
      ring_nf
    rw [he,← mul_assoc,← mul_pow]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hh)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hg
  refine (mul_le_mul_of_nonneg_left he hx).trans ?_
  rw [mul_add,mul_comm X t⁻¹,mul_left_comm X]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
    (mul_le_mul_of_nonneg_left hg (by positivity))

def priceRate (Q K E D α : ℝ) := 2*Q + (9*K*E + 2*Q * Real.exp (α*D))

theorem force_decay (p q : UnitTorus) (h : SymField V) (g : SymField U)
    (hh : InRange μ V x K E D α) (hg : InRange μ U x K E D α)
    (hs : InRange μ (V+U) x K E D α)
    (ha : 0 < A) (hb : 0 < B) (hu : Rms μ V x A) (hv : Rms μ U x B)
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hα : 0 < α) (hn : 1 ≤ N)
    (hQ : 0 ≤ Q) (hprod : A*B ≤ Q*tiny N^514) :
    ‖twoForce μ V U x p q‖ ≤ priceRate Q K E D α * tiny N^513 /
      (Real.exp x)^4 * radial (α/769) (Real.exp x) (p-q) := by
  let R := 9*K*E + 2*Q*Real.exp (α*D)
  have he : 0 ≤ R := by unfold R; positivity
  have ht := tiny_pos (zero_lt_one.trans_le hn)
  have hs' := tiny_small hn
  have hl := (force_rms p q hh hg ha hb hu hv).trans
    (div_le_div_of_nonneg_right
      ((mul_assoc 2 A B).le.trans (mul_le_mul_of_nonneg_left hprod zero_le_two))
      (by positivity : 0 ≤ Real.exp x ^ 4))
  have hr : ‖twoForce μ V U x p q‖ ≤ R/(Real.exp x)^4 * radial α (Real.exp x) (p-q) := by
    rcases le_or_gt (D * Real.exp x) (dist p q) with hd|hd
    · refine (force_far p q ‹SymField V› g hh hg hs hd).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (by positivity)) (radial_pos _ _ _).le)
    refine hl.trans ?_
    rw [radial,dist_zero_right,← dist_eq_norm p q,Real.exp_neg,← div_eq_mul_inv,
      le_div_iff₀ (Real.exp_pos _),div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hQ (pow_le_one₀ ht.le hs')) zero_le_two)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((div_lt_iff₀ (Real.exp_pos x)).mpr hd).le
        hα.le)) (Real.exp_pos _).le (by positivity)
  rw [radial,show α*(dist (p-q) 0/Real.exp x) =
    769*(α/769*(dist (p-q) 0/Real.exp x)) by ring] at hr
  refine (combine ht (norm_nonneg _) hl hr).trans
    (mul_le_mul_of_nonneg_right ?_ (radial_pos _ _ _).le)
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  change _ ≤ (2*Q+R) * tiny N^513
  rw [add_mul,mul_comm R,show (514:ℕ) = 513+1 by decide,pow_succ]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one ht.le hs' (by decide)) he)
  field_simp
  ring

theorem pair_rms {C : ℝ} (h : SymField V) (g : SymField U)
    (hh : InRange μ V x K E D α) (hg : InRange μ U x K E D α)
    (hs : InRange μ (V+U) x K E D α)
    (ha : 0 < A) (hb : 0 < B) (hu : Rms μ V x A) (hv : Rms μ U x B)
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hα : 0 < α) (hn : 1 ≤ N)
    (hQ : 0 ≤ Q) (he : A*B ≤ Q*tiny N^514) (d : SpatialCost (α/769) C) :
    volumeCost (pairSource μ V U x) ≤ priceRate Q K E D α * C * tiny N / N := by
  have ht := tiny_pos (zero_lt_one.trans_le hn)
  have hk : 0 ≤ priceRate Q K E D α := by unfold priceRate; positivity
  have hv' := Real.exp_pos x
  refine (d.l1 (u := pairSource μ V U x) hv'
    (by positivity : 0 ≤ priceRate Q K E D α * tiny N^513 / (Real.exp x)^4) ?_).trans_eq ?_
  · filter_upwards [h.observed.two_points μ g.observed x] with p hp
    rw [hp]
    refine (norm_integral_le_of_norm_le (integrable_const
      (priceRate Q K E D α * tiny N^513 / (Real.exp x)^4 * radial (α/769) (Real.exp x) p))
      (.of_forall fun q => ?_)).trans_eq
      (by rw [integral_const,measureReal_univ_eq_one,one_smul])
    simpa only [sub_sub_cancel] using force_decay q (q-p) h g hh hg hs ha hb hu hv hK hE hα hn hQ he
  rw [show (513:ℕ) = 512+1 by decide,pow_succ,tiny_512 (zero_lt_one.trans_le hn)]
  field_simp
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark
