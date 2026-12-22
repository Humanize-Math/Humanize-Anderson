import Critical.AlarmMaskCompact
import Critical.AlarmRawWindow
import Critical.AlarmMaskTails

/-! The normalized response to a fixed test has bounded L² mass in
each larger ball. The bound is uniform over both backward indices.
Disjoint cells of the smaller scale are counted by packing. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter Method
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance colMaskBallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}



open Mass

namespace Mass

variable {η w M : ℝ} (b : Cover η)

theorem slice_squares (u : UnitTorusL2) : ∑ i, ‖slice b i u‖^2 = ‖u‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have he (f : UnitTorusL2) : (↑(‖f‖^2):ℂ) = ⟪f,f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  simp_rw [he,slice_inner,← sum_inner,slice_sum]

theorem cell_ball (hη : 0 < η) (hu : η ≤ 1) (hw : η ≤ w) (hm : 0 ≤ M)
    (u : UnitTorusL2) (h : ∀ i, ‖slice b i u‖ ≤ η^2*M) (y : UnitTorus) :
    ‖restrictedTorusL2 (Metric.closedBall y w) Metric.isClosed_closedBall.measurableSet u‖ ≤
      49*w^2*M := by
  let S := Metric.closedBall y w
  let g := restrictedTorusL2 S Metric.isClosed_closedBall.measurableSet u
  have he : ⇑g =ᵐ[(volume : Measure UnitTorus)] S.indicator u :=
    by unfold g; exact MemLp.coeFn_toLp _
  have hw' := hη.trans_le hw
  let D := 3*w/η
  have hd : D*η = 3*w := div_mul_cancel₀ _ hη.ne'
  have hD : 0 < D := by unfold D; positivity
  have hi (i : Fin b.n) : ‖slice b i g‖^2 ≤
      (Metric.ball (b.center i) (D*η)).indicator (fun _ => (1:ℝ)) y * (η^2*M)^2 := by
    by_cases hz : y ∈ Metric.ball (b.center i) (D*η)
    · rw [Set.indicator_of_mem hz,one_mul]
      refine pow_le_pow_left₀ (norm_nonneg _) (le_trans ?_ (h i)) _
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [slice_ae b i g,slice_ae b i u,he] with z h₁ h₂ h₃
      rw [h₁,h₂]
      by_cases hj : z ∈ b.label ⁻¹' ({i} : Set (Fin b.n))
      · rw [Set.indicator_of_mem hj,Set.indicator_of_mem hj,h₃]
        by_cases hs : z ∈ S
        · rw [Set.indicator_of_mem hs]
        · rw [Set.indicator_of_not_mem hs,norm_zero]
          exact norm_nonneg _
      · rw [Set.indicator_of_not_mem hj,Set.indicator_of_not_mem hj]
    · have h₀ : slice b i g = 0 := by
        apply Lp.ext
        filter_upwards [slice_ae b i g,he,Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)]
          with z h₁ h₂ h₃
        rw [h₁,h₃,Pi.zero_apply]
        by_cases hj : z ∈ b.label ⁻¹' ({i} : Set (Fin b.n))
        · rw [Set.indicator_of_mem hj,h₂]
          apply Set.indicator_of_not_mem
          intro hs
          apply hz
          change dist z y ≤ w at hs
          rw [Metric.mem_ball,hd]
          linarith only [site_radius b i hj,hs,hw,hw',dist_triangle y z (b.center i),dist_comm z y]
        · rw [Set.indicator_of_not_mem hj]
      rw [h₀,norm_zero,Set.indicator_of_not_mem hz,zero_mul]
      norm_num
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [slice_squares,← Finset.sum_mul] at hs
  have h₀ : 2*D+1 ≤ 7*w/η := by
    unfold D
    apply (le_div_iff₀ hη).mpr
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hη.ne']
    linarith only [hw]
  refine le_of_sq_le_sq (hs.trans ((mul_le_mul_of_nonneg_right ((b.overlap hη hu hD y).trans
    (pow_le_pow_left₀ (by positivity) h₀ 4)) (sq_nonneg _)).trans_eq ?_)) (by positivity)
  field_simp
  ring

theorem normalized_ball {δ κ s : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    (p : Medium a d s δ) (hs : s = η^2)
    (hη : 0 < η) (hu : η ≤ 1) (hπ : 2*Real.pi*η ≤ 1)
    {G : KineticMatrix} {hG : matrixCube G (1/8)} (ha : a = matrixHeat G hG)
    (he : d = matrixKinetic G hG) (hk : Slope δ κ) (hd : 0 < δ)
    (hp : Decay.Prepared p.U η heatCost)
    (hm : 0 ≤ M) (u : UnitTorusL2) (h : ∀ᵐ z ∂(volume : Measure UnitTorus), ‖u z‖ ≤ M)
    (y : UnitTorus) (hw : η ≤ w) :
    ‖restrictedTorusL2 (Metric.closedBall y w) Metric.isClosed_closedBall.measurableSet
      (p.step.R ((s⁻¹:ℝ) • u))‖ ≤ 49*w^2*(greenCost δ κ 1*(16*M)) := by
  subst s a d
  let b := (cover hη).some
  have h₀ := hk.2 hη hu hπ hG p hp
  have hh (i : Fin b.n) : ‖slice b i (((η^2)⁻¹:ℝ) • u)‖ ≤ 16*M := by
    refine (slice_lp b i hη (mul_nonneg (inv_nonneg.mpr (sq_nonneg η)) hm) ?_).trans_eq ?_
    · filter_upwards [h,Lp.coeFn_smul ((η^2)⁻¹:ℝ) u] with z hz hs
      rw [hs,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg η))]
      exact mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr (sq_nonneg _))
    · field_simp
      ring
  have hg := greenCost_nonneg hd κ 1
  refine cell_ball b hη hu hw (by positivity) _ ?_ y
  intro i
  have hl := Mass.ball_uniform hη hu hd hk.1 h₀ b (by positivity) hh (b.center i) 1
  rw [one_mul,mul_assoc] at hl
  exact (slice_ball b i _).trans hl

end Mass

namespace Series

theorem ball_uniform (x : Series v z) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop) (k : RareWeakPDETest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ d j : ℕ, ∀ (y : UnitTorus) (w : ℝ),
      Real.sqrt ((x.track n).level (d+j)).s ≤ w →
      ‖restrictedTorusL2 (Metric.closedBall y w) Metric.isClosed_closedBall.measurableSet
        (x.inverseLift d (j,n) k.asLp)‖ ≤ C*(w^2/(v n).time) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨κ,hk⟩ := slope hd
  obtain ⟨A,hA⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  have ha := (norm_nonneg _).trans (hA 0)
  have hg := greenCost_nonneg hd κ 1
  have ht : Tendsto (fun n => (v n).radius) atTop (𝓝 0) := by
    have hh := ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hp).inv_tendsto_atTop.sqrt
    rw [Real.sqrt_zero] at hh
    refine hh.congr' (.of_forall fun n => ?_)
    change Real.sqrt (((windows v z n).L^2)⁻¹) = _
    rw [Window.inv_sq]
    rfl
  have ht' := ht.const_mul (2*Real.pi)
  rw [mul_zero] at ht'
  refine ⟨49*(greenCost (10*q.setup.δ) κ 1*(16*A)),by positivity,?_⟩
  filter_upwards [eventually_support_subset_rareCenteredOpenCell hp k,
    ht.eventually (ge_mem_nhds zero_lt_one),ht'.eventually (ge_mem_nhds zero_lt_one)]
    with n hs hu hπ
  intro d j y w hw
  let b := v n
  let t := x.track n
  let η := Real.sqrt (t.level (d+j)).s
  have hη : 0 < η := Real.sqrt_pos.mpr (t.level (d+j)).stage.pos
  have he : (t.level (d+j)).s = η^2 := (Real.sq_sqrt (t.level (d+j)).stage.pos.le).symm
  have hη' : η ≤ b.radius := Real.sqrt_le_sqrt (t.prior _)
  have hj : b.j-(d+j) < b.p.r.k := (Nat.sub_le _ _).trans_lt b.inside
  obtain ⟨G,hG,hD,hA'⟩ := (hr n).represent (b.j-(d+j))
  have h : Decay.Prepared (t.medium (d+j)).U η heatCost := (hr n).prepared hj (z n) hη
    (((b.p.r.step _ hj).1.trans_eq (t.medium_time (d+j)).symm).trans_eq he)
  let a := windows v z n
  have h₀ : ∀ᵐ u ∂(volume : Measure UnitTorus), ‖a.view.adjoint k.asLp u‖ ≤ a.t⁻¹*A := by
    filter_upwards [a.test_lift k hs] with u hu
    rw [hu,a.testC_eq k hs,Complex.norm_real,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr a.pos.le)]
    exact mul_le_mul_of_nonneg_left (hA _) (inv_nonneg.mpr a.pos.le)
  refine (normalized_ball (t.medium (d+j)) he hη (hη'.trans hu)
    ((mul_le_mul_of_nonneg_left hη' (by positivity)).trans hπ) hA' hD hk hd h
    (mul_nonneg (inv_nonneg.mpr a.pos.le) ha) _ h₀ y hw).trans_eq ?_
  change _ = _ * (w^2 / a.t)
  ring

end Series
end Critical.Shield.Alarm
