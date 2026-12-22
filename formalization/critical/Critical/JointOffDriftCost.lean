import Critical.JointOffTestedCost

/-! The transfer cost on a physical arc depends only on the relative
radius, not on the number of earlier insertions. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B T : ℝ}

theorem drift_cost (htest : 0 ≤ T) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {R : ℝ}, Real.exp x ≤ R → ∀ (d : Probe R T) z, |drift r d j x z| ≤ C/(Real.exp x/R)^2 := by
  obtain ⟨A,b,hA,hb,h⟩ := kernel_cost q (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨D,γ,hd,hγ,hM⟩ := Gaussian.link_bound
  obtain ⟨C,hC,hc⟩ := triple_cost hb hγ hA hd
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨2*(C*T),2*N₀,by positivity,?_⟩
  intro s v ho hlen r j hj x hx R hR d z
  have hn : N₀ ≤ v.p.N := by linarith only [hlen,ho.high]
  have h₂ := (interval m r hj hx).2
  have hj' := (hj.trans r.prior).trans_lt v.inside
  have hw : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact h₂.trans (v.p.r.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hN₀ v.p.N hn v.p.i ho.start.low).patch v.p.r _ hj')
  have ht : 4*(radiusTime x/8) ≤ 1 := by
    unfold radiusTime
    linarith only [pow_le_one₀ (Real.exp_pos x).le hw (n := 2)]
  have he := h r ho hj hx hw hπ (Force.eighth x) (by unfold radiusTime; ring) ht
  have hr := lt_of_lt_of_le (Real.exp_pos x) hR
  have hu : radiusTime x/8 ≤ R^2/8 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hR _) (by norm_num)
  obtain ⟨G,hG,_,hs⟩ := ho.reference j
  have hm : Link (Gaussian.link v.p.a x) (Real.exp x) D γ := by rw [hs]; exact hM hG x hw hπ
  have hh (u : Space Ω) : |d.eval (r.velocity j x u)| ≤ C*T/(Real.exp x/R)^2 := by
    let V := r.field j x u
    have hk (p y : UnitTorus) :
        |raw (Force.eighth x) V (p,y)| ≤ A*(Real.exp x)⁻¹^6*edge b (Real.exp x) p y := by
      refine (Complex.abs_re_le_norm (physicalHeatSmoothedKernel (Force.eighth x) V (p,y))).trans ?_
      rw [inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
      exact he u p y
    rw [← d.pair (Force.eighth x) hu,physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ]
    change |∫ p, d.test (radiusTime x/8) p * raw (Force.eighth x) (V*connector v.p.a x*V) p
      ∂haar| ≤ _
    rw [velocity_pair _ _ _ (r.field_symm ho hj hx u) (field_real r ho hj hx u)]
    exact hc (Real.exp_pos x) hr htest _ _ _ (d.left _ ⟨(Force.eighth x).le,hu⟩) hk hm
  have hi := norm_integral_le_of_norm_le_const (μ := supply P) (f := fun u => d.eval (r.velocity j x u))
    (C := C*T/(Real.exp x/R)^2) (.of_forall fun u => by rw [Real.norm_eq_abs]; exact hh u)
  rw [measureReal_univ_eq_one,mul_one,Real.norm_eq_abs] at hi
  exact (abs_sub _ _).trans ((add_le_add (hh z) hi).trans_eq (by ring))

end Critical.Shield.Alarm.OffBall.Source
