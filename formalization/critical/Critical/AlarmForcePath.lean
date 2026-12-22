import Critical.AlarmForceMoment
import Critical.JointOffVelocityBound

/-! Pointwise cumulant envelopes at the physical radii of the retained evolution. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance forcePathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}


namespace Visit.Retained
variable (r : v.Retained)

local notation "N" => v.p.i.length
local notation "x₀" => r.logRadius 0

structure PointControl (H κ : ℝ) : Prop where
  positive : 0 ≤ H
  crude : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    |r.level j x| ≤ H/Real.sqrt N ∧ |r.profile j x| ≤ H/Real.sqrt N/fourthRoot N
  force : ∀ j ≤ r.k, ∀ x ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
    Force.Pointwise (law P : Measure (Space Ω)) (r.field j x) x (r.profile j x)
      (H/N/fourthRoot N) (H/N/N + H/N * Real.exp (-(x-x₀))) κ

theorem small_radii (h : v.p.Origin W φ L B)
    (hπ : 2*Real.pi ≤ Real.exp (β/2*N)) {j : ℕ} (hj : j ≤ r.k)
    {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Real.exp x ≤ 1 ∧ 2*Real.pi*Real.exp x ≤ 1 := by
  have he : Real.exp x ≤ Real.exp (-(β/2*N)) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [sq (Real.exp (-(β/2*N))),← Real.exp_add]
    refine (r.smooth_times hj hx).2.trans
      ((v.p.r.last (j+1) ((hj.trans r.prior).trans_lt v.inside)).trans (Real.exp_le_exp.mpr ?_))
    linarith only [mul_le_mul_of_nonneg_left h.high q.setup.beta.le]
  refine ⟨he.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (half_pos q.setup.beta).le v.p.i.length_pos.le))),?_⟩
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  exact hπ

theorem PointControl.source {r : v.Retained} {H κ C δ J γ : ℝ}
    (d : r.PointControl H κ) (h : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hπ : 2*Real.pi ≤ Real.exp (β/2*N))
    (s : SpatialCost δ C) (hκ : δ ≤ κ) (hg : 3*δ ≤ γ) (hd : 0 ≤ J)
    (hk : ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (l : ℝ), Real.exp l ≤ 1 → 2*Real.pi*Real.exp l ≤ 1 → ∀ x y,
      ‖Force.kernel (matrixHeat G hG) l (x,y)‖ ≤
        J/(Real.exp l)^2*Real.exp (-γ*(dist x y/Real.exp l))) :
    r.SourceControl ((1+3*J*C^2)*H) δ := by
  have hh := d.positive
  have h₀ : H ≤ (1+3*J*C^2)*H := le_mul_of_one_le_left hh (le_add_of_nonneg_right (by positivity))
  have hf : 0 < fourthRoot N := Real.exp_pos _
  have hn := v.p.i.length_pos
  refine ⟨hh.trans h₀,?_,?_⟩
  · intro j hj x hx
    obtain ⟨hy,hz⟩ := d.crude j hj x hx
    have hu := div_le_div_of_nonneg_right h₀ (Real.sqrt_nonneg N)
    exact ⟨hy.trans hu,hz.trans (div_le_div_of_nonneg_right hu hf.le)⟩
  · intro j hj x hx
    obtain ⟨G,hG,_,hs⟩ := h.reference j
    have hx' := Ioo_subset_Icc_self hx
    obtain ⟨hl,hu⟩ := r.small_radii h hπ hj hx'
    refine (d.force j hj x hx).source hG hs (r.inputs h hj hx')
      (r.smooth_center h hmv hj hx').2 s hκ hg hd ?_ (by positivity) (by positivity) ?_ ?_
    · intro y
      rw [hs]
      exact hk hG x hl hu _ _
    · refine (mul_le_mul_of_nonneg_right (show 2*J*C^2 ≤ 1+3*J*C^2 by
        linarith only [mul_nonneg hd (sq_nonneg C)]) (by positivity : 0 ≤ H/N/fourthRoot N)).trans_eq ?_
      ring
    · refine (mul_le_mul_of_nonneg_right (show 3*J*C^2 ≤ 1+3*J*C^2 from
        le_add_of_nonneg_left zero_le_one)
        (by positivity : 0 ≤ H/N/N + H/N*Real.exp (-(x-r.logRadius 0)))).trans_eq ?_
      ring

end Visit.Retained

structure PointSources (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop where
  smooth : ∃ (A κ : ℝ) (e : ℕ → ℝ), 0 < κ ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
    (step n).PointControl (e n) κ

theorem PointSources.anchors {step : ∀ n, (b n).Retained}
    (d : PointSources W φ L B step) (hmv : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop) (r : Reference b) : Anchors W φ L B step := by
  obtain ⟨A,κ,e,hκ,he,hs⟩ := d.smooth
  obtain ⟨J,γ,hd,hγ,hk⟩ := OffBall.Gaussian.kernel_bound
  let δ := min κ (γ/3)
  have hδ : 0 < δ := lt_min hκ (by positivity)
  have hg : 3*δ ≤ γ := by linarith only [show δ ≤ γ/3 from min_le_right _ _]
  obtain ⟨C,hC⟩ := spatial_cost hδ
  have ht := he.const_mul (1+3*J*C^2)
  rw [mul_zero] at ht
  have hw := Real.tendsto_exp_atTop.comp (hl.const_mul_atTop (half_pos q.setup.beta))
  refine Columns.anchors (ColumnSources.columns ?_ hl) hmv hl r
  refine ⟨A,δ,_,hδ,ht,?_⟩
  filter_upwards [hs,hw.eventually (eventually_ge_atTop (2*Real.pi))] with n hn hπ
  obtain ⟨c,hc,_⟩ := hn.1
  exact ⟨hn.1,hn.2.source hc.origin hmv hπ hC (min_le_left _ _) hg hd hk⟩

end Critical.Shield.Alarm
