import Critical.AlarmPairHeat
import Critical.AlarmScalePowers

/-! The two-slot estimate retains a spatial first moment. The small
power lost to spatial interpolation fits the covariance budget. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.PairHeat
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairMomentProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
  {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x κ K W w H N : ℝ}

theorem ordinary {F : Ends (Fin 2) → ℂ} (p : Price κ w W F)
    (hk : 0 < κ) (hw : 0 < w) : (∫ z, ‖F z‖) ≤ W := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  refine le_trans ?_ p.pay
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((weighed_cont p.cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (.of_forall fun z => ?_)
  have hz := extent_nonneg z
  exact le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp_iff.mpr (by positivity))

theorem diagonal_price (h : Inputs V D a x) (hk : 0 < κ)
    (p : Price κ (Real.exp x) W (pair μ V x))
    (q : Price κ (Real.exp x) H (smear (I := Fin 2) x)) :
    Price κ (Real.exp x) (W+W*H) (cleared μ V x) := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hb : ‖(charge μ V:ℂ)‖ ≤ W := by
    rw [← pair_mass μ h]
    exact (norm_integral_le_integral_norm _).trans (ordinary p hk (Real.exp_pos _))
  have hW := (norm_nonneg _).trans hb
  refine ⟨cleared_cont μ (limited h) x,?_,?_⟩
  · intro t z
    change pair μ V x _ - (charge μ V:ℂ)*smear x _ = pair μ V x z - (charge μ V:ℂ)*smear x z
    rw [p.stationary,q.stationary]
  · have hi := (weighed_cont (κ := κ) (w := Real.exp x) p.cont).integrable_of_hasCompactSupport
      (μ := volume) (HasCompactSupport.of_compactSpace _)
    have hj := ((weighed_cont (κ := κ) (w := Real.exp x) q.cont).integrable_of_hasCompactSupport
      (μ := volume) (HasCompactSupport.of_compactSpace _)).const_mul W
    refine le_trans ?_ (add_le_add p.pay (mul_le_mul_of_nonneg_left q.pay hW))
    rw [← integral_const_mul,← integral_add hi hj]
    refine integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (hi.add hj) (.of_forall fun z => ?_)
    change weighed _ _ _ z ≤ weighed _ _ _ z + W*weighed _ _ _ z
    unfold weighed
    rw [mul_left_comm W,← mul_add]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Real.exp_pos _).le
    rw [norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem ordinary_price {F : Ends (Fin 2) → ℂ} (hc : Continuous F)
    (hs : ∀ t z, F (fun i => z i+t) = F z) (hp : cost κ x F ≤ W) :
    Price κ (Real.exp x) W F := by
  refine ⟨hc,hs,?_⟩
  unfold cost at hp
  rwa [show 2*2 = (4:ℕ) by decide,mul_div_cancel_right₀ _ (pow_ne_zero _ (Real.exp_pos _).ne')] at hp

theorem pair_refine (hK : 0 ≤ K) (hn : 1 ≤ N) (hs : SlotBound μ V x 2 (slotSize N))
    (hp : Spread κ (Real.exp x) K (pair μ V x)) :
    Spread (κ/769) (Real.exp x) ((cumulantWeightSum (Fin 2)+K)*tiny N^509) (pair μ V x) := by
  have ht := tiny_pos (zero_lt_one.trans_le hn)
  have he := hs.production hs 0
  have hv : vary V V (0 : Fin 2) = fun _ => V := by funext i; simp [vary]
  rw [hv,show 2-1 = (1:ℕ) by decide,pow_one] at he
  have hb : Height (n := 2) x (cumulantWeightSum (Fin 2)*tiny N^510) (pair μ V x) := by
    rw [show (510:ℕ) = 255+255 from rfl,pow_add]
    exact he
  have hl := hp.refine_bound ht hb
  have hu : (tiny N)⁻¹*(cumulantWeightSum (Fin 2)*tiny N^510)+tiny N^768*K ≤
      (cumulantWeightSum (Fin 2)+K)*tiny N^509 := by
    rw [add_mul]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [← div_eq_inv_mul,div_eq_iff ht.ne',pow_succ _ 509]
      ring
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht.le (tiny_small hn) (by decide)) hK
  intro z i j
  exact (hl z i j).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu
    (by positivity)) (Real.exp_pos _).le)

theorem moment (hK : 0 ≤ K) (hk : 0 < κ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N in atTop, ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
      [IsProbabilityMeasure μ] {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ},
      Inputs V D a x → Stationary μ V x → Real.exp x ≤ 1 →
      SlotBound μ V x 2 (slotSize N) → Spread κ (Real.exp x) K (pair μ V x) →
      Price γ (Real.exp x) (tiny N^508) (cleared μ V x) := by
  let b := κ/769
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨J,hJ⟩ := spatial_cost (div_pos hb (by norm_num : (0:ℝ) < 16))
  obtain ⟨L,hL⟩ := spatial_cost hb
  obtain ⟨A,hA⟩ := heat_bound b
  let P := (cumulantWeightSum (Fin 2)+K)*(1+J)^7
  let Q := A^4*L*(1+J)^7
  refine ⟨b/1024,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),tiny_margins (P+P*Q)] with N hn hn'
  intro Z _ μ _ V D a x h hs hw hslot hp
  have ht := tiny_pos (zero_lt_one.trans_le hn)
  have hc := cumulantWeightSum_nonneg (Fin 2)
  have hl := hL.bound
  have hi := limited h
  have hu := pair_refine hK hn hslot hp
  have h₁ := ordinary_price (pair_cont μ hi x) (hs 2)
    (hu.cost_bound hb (by positivity) (by decide) (by decide) hJ (pair_cont μ hi x) (hs 2))
  have h₂ := ordinary_price (smear_cont x) (fun t z => smear_shift x z t)
    (((hA hw).spread_smear hL).cost_bound hb (by positivity) (by decide) (by decide) hJ
      (smear_cont x) (fun t z => smear_shift x z t))
  have he := diagonal_price h (by positivity) h₁ h₂
  refine ⟨he.cont,he.stationary,he.pay.trans ?_⟩
  have hu' := mul_le_mul_of_nonneg_right (hn'.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    (pow_nonneg ht.le 508)
  unfold P Q at hu'
  rw [pow_succ _ 508]
  linarith only [hu']

end Critical.Shield.Alarm.Mass.Force.PairHeat
