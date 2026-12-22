import Critical.AlarmSourceVelocity

/-! The two driving terms imply the asymptotic variance law. The powers
are chosen so the product of the covariance and its derivative is small
on the scale of the contracted fourth moment. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance sourceFlowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Mass

theorem source_product {N H c : ℝ} (hn : 1 ≤ N) (hh : 0 ≤ H) (hu : H ≤ 1)
    (hc : |c| ≤ H/Real.sqrt N/fourthRoot N) :
    |c| * (H/N/fourthRoot N) ≤ H/N/N := by
  have hp := zero_lt_one.trans_le hn
  have hw : 0 < fourthRoot N := Real.exp_pos _
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ H/N/fourthRoot N)).trans ?_
  have he : H/Real.sqrt N/fourthRoot N * (H/N/fourthRoot N) = H*(H/N/N) := by
    rw [div_mul_div_comm _ _ _ (fourthRoot N),← sq,fourthRoot_two hp]
    field_simp
    exact Or.inl (by rw [mul_comm (Real.sqrt N),mul_assoc,Real.mul_self_sqrt hp.le])
  exact he.le.trans (mul_le_of_le_one_left (by positivity) hu)

end Mass

namespace Visit.Retained
variable {r : v.Retained}


local notation "N" => v.p.i.length
local notation "x₀" => r.logRadius 0



theorem SourceControl.moments {H κ C J : ℝ} (s : r.SourceControl H κ) (d : SpatialCost κ C)
    (hj : 1 ≤ J) (hd : ∀ x, LocalizedCost x J (Mass.diagonal x))
    (h : v.p.Origin W φ L B) (hn : 1 ≤ N) (hu : H ≤ 1) :
    r.SmoothMoments ((1+(14+J)*C)*H) := by
  have hp := v.p.i.length_pos
  have hC := d.bound
  have hh := s.positive
  have hJ := zero_le_one.trans hj
  let R := 1+(14+J)*C
  have h₀ : H ≤ R*H := le_mul_of_one_le_left hh (le_add_of_nonneg_right (by positivity))
  have h₁ : (1+J)*C ≤ R := by unfold R; linarith only [hC]
  have h₂ : 13*C ≤ R := by unfold R; linarith only [hC,mul_nonneg hJ hC]
  have hw := fourthRoot_ge hn
  have hw' := zero_lt_one.trans_le hw
  refine ⟨hh.trans h₀,?_,?_,?_⟩
  · intro j hk x hx
    have hg := div_le_div_of_nonneg_right h₀ (Real.sqrt_nonneg N)
    obtain ⟨ha,hb⟩ := s.crude j hk x hx
    exact ⟨ha.trans hg,hb.trans ((div_le_self (by positivity) hw).trans hg)⟩
  · intro j hk x hx
    have hr := r.observable h hk (Ioo_subset_Icc_self hx)
    have hv := r.observable_velocity h hk (Ioo_subset_Icc_self hx)
    have he := (r.insertion_same h hk hx x).1
    have hc := (s.force j hk x hx).pair d hr hv (by positivity) (hd x) he
    refine hc.2.mono ?_
    rw [← mul_assoc]
    exact (mul_le_mul h₁ (div_le_self (by positivity) hw) (by positivity)
      (by unfold R; positivity)).trans_eq (by unfold R; ring)
  · intro j hk x hx
    obtain ⟨G,hG,_,hs⟩ := h.reference j
    have hr := r.observable h hk (Ioo_subset_Icc_self hx)
    have hv := r.observable_velocity h hk (Ioo_subset_Icc_self hx)
    have he := (r.insertion_same h hk hx x).1
    have hf := s.force j hk x hx
    have hc := (hf.pair d hr hv (by positivity) (hd x) he).1
    have ha := hf.cubic d hr hv hG (show v.p.a.ω = matrixSymbol G by rw [hs]; rfl)
      (by positivity) hc
    refine ha.trans (mul_le_mul_of_nonneg_left ?_ (Mass.pos _).le)
    have hb := source_product hn hh hu (s.crude j hk x (Ioo_subset_Icc_self hx)).2
    have ht := mul_le_mul_of_nonneg_left hb (show 0 ≤ 12*C by positivity)
    have he₁ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H/N/N by positivity)
    have he₂ := mul_le_mul_of_nonneg_right (show C ≤ R by linarith only [h₂,hC])
      (show 0 ≤ H/N*Real.exp (-(x-x₀)) by positivity)
    change _ ≤ R*H/N/N + R*H/N * Real.exp (-(x-x₀))
    simp only [div_eq_mul_inv] at ht he₁ he₂ ⊢
    linarith only [ht,he₁,he₂]

end Visit.Retained

structure ColumnSources (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop where
  smooth : ∃ (A κ : ℝ) (e : ℕ → ℝ), 0 < κ ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
    (step n).SourceControl (e n) κ

theorem ColumnSources.columns {step : ∀ n, (b n).Retained}
    (d : ColumnSources W φ L B step) (hl : Tendsto (length b) atTop atTop) :
    Columns W φ L B step := by
  obtain ⟨A,κ,e,hκ,he,hs⟩ := d.smooth
  obtain ⟨C,hC⟩ := spatial_cost hκ
  obtain ⟨J,hJ,hj⟩ := localized_diagonal
  have ht := he.const_mul (1+(14+J)*C)
  rw [mul_zero] at ht
  refine ⟨A,_,ht,?_⟩
  filter_upwards [hs,hl.eventually (eventually_ge_atTop (1:ℝ)),he.eventually (ge_mem_nhds zero_lt_one)]
    with n hn h₁ h₂
  obtain ⟨c,hc,_⟩ := hn.1
  exact ⟨hn.1,hn.2.moments hC hJ hj hc.origin h₁ h₂⟩

end Critical.Shield.Alarm
