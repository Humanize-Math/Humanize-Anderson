import Critical.JointScanJumps

/-! The common mixed-time test yields a centered observable across
the full physical scan, with identical values at a retained cut. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


/-- A common test up to a specified log radius. Its spatial normalization
uses the visit radius R even when the last heat time is much smaller. -/
structure Probe (R T : ℝ) where
  stop : ℝ
  eval : UnitTorusOperator →L[ℝ] ℝ
  test : ℝ → Test
  left : ∀ x ≤ stop, ∀ u v,
    ‖test (radiusTime x/8) (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u
  pair : ∀ x ≤ stop, ∀ V : UnitTorusOperator,
    physicalFullKernelCellPairing (Force.eighth x) (fun _ : Unit => V)
      (test (radiusTime x/8)) univ () = eval V
  meas : ∀ {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator},
    (∀ u, Measurable (fun z => V z u)) → Measurable (fun z => eval (V z))

theorem Probe.observed_eq {R T : ℝ} (d : Probe R T) {Z : Type} [MeasurableSpace Z]
    (μ : Measure Z) {x : ℝ} (hu : x ≤ d.stop) (V : Z → UnitTorusOperator) :
    observed μ id (raw (Force.eighth x) ∘ V) (d.test (radiusTime x/8)) =
      centeredKernelStatistic μ (fun z => d.eval (V z)) :=
  congrArg (centeredKernelStatistic μ) (funext fun z => d.pair _ hu (V z))

section
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}

variable {R T a b : ℝ} (d : Probe R T)

def reading (j : ℕ) (x : ℝ) : Space Ω → ℝ :=
  centeredKernelStatistic (supply P) (fun z => d.eval (r.field j x z))

def drift (j : ℕ) (x : ℝ) : Space Ω → ℝ :=
  centeredKernelStatistic (supply P) (fun z => d.eval (r.velocity j x z))

theorem drift_eq (j : ℕ) {x : ℝ} (hR : x ≤ d.stop) :
    drift r d j x = slope r j x (d.test (radiusTime x/8)) :=
  (d.observed_eq _ hR _).symm

theorem path_moments (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (ab : Icc a b ⊆ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Nonempty (Moment a b (fun t z => d.eval (r.field j t z))) ∧
    Nonempty (Moment a b (fun t z => d.eval (r.velocity j t z))) ∧
    ∀ x ∈ Ioo a b, ∀ z, HasDerivAt (fun t => d.eval (r.field j t z)) (d.eval (r.velocity j x z)) x := by

  obtain ⟨C,hC,hb⟩ := r.bounded h hj
  have hf (z) : ContinuousOn (fun s => r.field j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    fun s hs => (r.flow h hj hs z).continuousWithinAt
  have hv (z) : ContinuousOn (fun s => r.velocity j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    ((hf z).mul (continuous_connector _).continuousOn).mul (hf z)
  refine ⟨⟨⟨‖d.eval‖*C,by positivity,?_,?_,?_⟩⟩,
    ⟨⟨‖d.eval‖*C,by positivity,?_,?_,?_⟩⟩,?_⟩
  · intro x hx z
    rw [← Real.norm_eq_abs]
    exact (d.eval.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hb _ (ab hx) z).1) (norm_nonneg _))
  · intro x hx
    exact d.meas (r.measurable_field h.regular hj (ab hx))
  · exact fun z => d.eval.continuous.comp_continuousOn ((hf z).mono ab)
  · intro x hx z
    rw [← Real.norm_eq_abs]
    exact (d.eval.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hb _ (ab hx) z).2) (norm_nonneg _))
  · intro x hx
    exact d.meas (r.measurable_velocity h.regular hj (ab hx))
  · exact fun z => d.eval.continuous.comp_continuousOn ((hv z).mono ab)
  · intro x hx z
    exact d.eval.hasFDerivAt.comp_hasDerivAt x
      ((r.flow h hj (ab (Ioo_subset_Icc_self hx)) z).hasDerivAt
        (Filter.mem_of_superset (Icc_mem_nhds hx.1 hx.2) ab))

theorem place_jump (h : v.p.Origin W φ L B) (hj : j < r.k) (hR : r.logRadius (j+1) ≤ d.stop) :
    let x := r.logRadius (j+1)
    (fun z => reading r d (j+1) x z - reading r d j x z) =
      pulse r j (d.test (radiusTime x/8)) := by
  intro x
  have hl := r.ordered j hj.le
  have hr := r.ordered (j+1) hj
  obtain ⟨⟨u⟩,_,_⟩ := path_moments r d h hj.le (Set.Subset.refl _)
  obtain ⟨⟨w⟩,_,_⟩ := path_moments r d h hj (Set.Subset.refl _)
  rw [pulse_eq,d.observed_eq _ hR]
  funext z
  simp only [reading,centeredKernelStatistic,map_sub]
  rw [integral_sub (w.int (left_mem_Icc.mpr hr)) (u.int (right_mem_Icc.mpr hl))]
  ring



theorem cut_reading (u : v.Retained) :
    reading r d u.k (Real.log (Real.sqrt v.cut)) =
      centeredKernelStatistic (supply P) (fun z => d.eval (u.effective z)) := by
  rw [reading,r.cut]
end

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B T : ℝ}

theorem drift_cost (htest : 0 ≤ T) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {R : ℝ}, Real.exp x ≤ R → ∀ d : Probe R T, x ≤ d.stop → ∀ z, |drift r d j x z| ≤ C/(Real.exp x/R)^2 := by
  obtain ⟨A,b,hA,hb,h⟩ := kernel_cost q (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨D,γ,hd,hγ,hM⟩ := Gaussian.link_bound
  obtain ⟨C,hC,hc⟩ := triple_cost hb hγ hA hd
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨2*(C*T),2*N₀,by positivity,?_⟩
  intro s v ho hlen r j hj x hx R hR d hu z
  have hn : N₀ ≤ v.p.N := by linarith only [hlen,ho.high]
  have h₂ := (r.interval hx).2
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
  obtain ⟨G,hG,_,hs⟩ := ho.reference j
  have hm : Link (Gaussian.link v.p.a x) (Real.exp x) D γ := by rw [hs]; exact hM hG x hw hπ
  have hh (u : Space Ω) : |d.eval (r.velocity j x u)| ≤ C*T/(Real.exp x/R)^2 := by
    let V := r.field j x u
    have hk (p y : UnitTorus) :
        |raw (Force.eighth x) V (p,y)| ≤ A*(Real.exp x)⁻¹^6*edge b (Real.exp x) p y := by
      refine (Complex.abs_re_le_norm (physicalHeatSmoothedKernel (Force.eighth x) V (p,y))).trans ?_
      rw [inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
      exact he u p y
    rw [← d.pair x hu,physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ]
    change |∫ p, d.test (radiusTime x/8) p * raw (Force.eighth x) (V*connector v.p.a x*V) p
      ∂haar| ≤ _
    rw [velocity_pair _ _ _ (r.field_symm ho hj hx u) (field_real r ho hj hx u)]
    exact hc (Real.exp_pos x) hr htest _ _ _ (d.left _ hu) hk hm
  have hi := norm_integral_le_of_norm_le_const (μ := supply P) (f := fun u => d.eval (r.velocity j x u))
    (C := C*T/(Real.exp x/R)^2) (.of_forall fun u => by rw [Real.norm_eq_abs]; exact hh u)
  rw [measureReal_univ_eq_one,mul_one,Real.norm_eq_abs] at hi
  exact (abs_sub _ _).trans ((add_le_add (hh z) hi).trans_eq (by ring))


end Critical.Shield.Alarm.OffBall.Source.Scan


