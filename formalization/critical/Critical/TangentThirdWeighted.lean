import Critical.TangentThirdDamping


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWeightedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {V : Channels Ω} {D g H : ℝ}

/-- Minimal scalar covariance prices plus the two source sums actually
used at external frequency k and internal frequency l. In particular
the lower orders are only tested on the three resonant frequencies. -/
structure Quote (μ : Measure Ω) (V : Channels Ω) (s D g H : ℝ) (k l : I) : Prop where
  constant : 0 ≤ D
  coupling : 0 ≤ g
  tangent : 0 ≤ H
  second : ‖pair μ (V 0 0).value (V 0 0).value‖ ≤ D*g^2
  second' : ‖d2 μ (V 0 0) (V 0 0)‖ ≤ D*g*H
  four : damping s l * ‖fourthRoute μ V k l‖ ≤
    3*D*g^3*H*weight s k*weight s l
  products : l ∈ resonance k → damping s l * ‖splitRoute μ V k l‖*s^2 ≤
    24*D^2*g^3*H*weight s k*weight s l

theorem quote_of_pieces {s : ℝ}
    (h : ∀ i j, Pieces μ (tile V i j) s D g H (spread s i j)) (k l : I) :
    Quote μ V s D g H k l := by
  have he := h 0 0
  have hi : tile V 0 0 (V 0 0) := .inl rfl
  have hj := he.second' _ _ hi hi
  rw [show spread s 0 0 = 1 by
    simp [spread,frequency,squareSum,periodicFrequency,gridPoint],mul_one] at hj
  have hh := (h k l).routes
  refine ⟨he.constant,he.coupling,he.tangent,he.second _ _ hi hi,hj,?_,fun _ => ?_⟩
  · exact (mul_le_of_le_one_left (norm_nonneg _) (damping_le he.positive.le l)).trans hh.1
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (damping_le he.positive.le l)) (sq_nonneg _)).trans hh.2

private theorem weighted_resonance (a : RealAxis.HeatSymbol) (t : ℝ) (l : I) {C : ℝ}
    {Y : ℂ} (hc : 0 ≤ C)
    (hy : damping (radiusTime t) l * ‖Y‖ * (radiusTime t)^2 ≤ C * weight (radiusTime t) l) :
    ‖(multiplier a t l:ℂ)*Y‖ ≤ 8*C := by
  have ht := pos t
  have hx : damping (radiusTime t) l * ‖Y‖ ≤
      C/(radiusTime t)^2 * weight (radiusTime t) l := by
    rwa [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos ht)]
  refine (damping_entry a t l (by positivity) hx).trans ?_
  have he : Real.exp (-(radiusTime t/4)*matrixSymbol 1 l) ≤ 1 := by
    rw [Real.exp_le_one_iff,matrixSymbol_one]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (massiveFrequency_pos zero_lt_one l).le
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) he)
    (by positivity : 0 ≤ C/(radiusTime t)^2)).trans_eq (by field_simp;ring)


theorem Balanced.weighted (h : Balanced μ V)
    (hp : ∀ k l, Quote μ V (radiusTime t) D g H k l) (a : RealAxis.HeatSymbol) :
    Price (radiusTime t) (loopCost D*g^3*H) (transport μ a t V) := by
  have ht := pos t
  have hD := (hp 0 0).constant
  have hg := (hp 0 0).coupling
  have hH := (hp 0 0).tangent
  have hT := Stay.traceMass_nonneg
  have hc : 0 ≤ loopCost D*g^3*H := by unfold loopCost; positivity
  refine ⟨ht,hc,fun k => ?_⟩
  let s := radiusTime t
  let C := 3*D*g^3*H*weight s k
  let B := 24*D^2*g^3*H*weight s k
  have hk := weight_pos ht k
  have hC : 0 ≤ C := by unfold C s; positivity
  have hB : 0 ≤ B := by unfold B s; positivity
  let F (l : I) := (multiplier a t l:ℂ)*thirdSource μ V k l
  change ‖∑' l, F l‖ ≤ _
  by_cases hs : Summable F
  · have hh (l : I) : ‖F l‖ ≤
        8*s^2*Real.exp (-(s/4)*matrixSymbol 1 l)*C +
          (if l ∈ resonance k then 8*B else 0) := by
      have he : thirdSource μ V k l = fourthRoute μ V k l + splitRoute μ V k l :=
        (add_sub_cancel _ _).symm
      unfold F
      rw [he,mul_add]
      refine (norm_add_le _ _).trans (add_le_add (damping_entry a t l hC (hp k l).four) ?_)
      by_cases hl : l ∈ resonance k
      · rw [if_pos hl]
        exact weighted_resonance a t l hB ((hp k l).products hl)
      simp [hl,h.off hl]
    apply le_of_tendsto' hs.hasSum.norm
    intro u
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hh l).trans ?_)
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul]
    have hQ : matrixCube 1 (1/8) := by intro i j;norm_num
    have hu : u.filter (· ∈ resonance k) ⊆ resonance k := fun l hl => (Finset.mem_filter.mp hl).2
    have hu' := (Nat.cast_le.mpr (Finset.card_le_card hu)).trans (resonance_le k)
    have hmass := Stay.massive_trace hQ (show 0 < s/4 by unfold s; positivity) u
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (show _ ≤ 128*Stay.traceMass from ?_) hC)
      (mul_le_mul_of_nonneg_right hu' (by positivity))) ?_
    · exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ) ≤ 128))
    unfold B C loopCost s
    ring_nf
    exact le_rfl
  rw [tsum_eq_zero_of_not_summable hs,norm_zero]
  exact mul_nonneg hc hk.le


end Critical.Tangent.Cubic
