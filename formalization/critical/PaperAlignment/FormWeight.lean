import Critical.AlarmTestingWeights

/-! Compact truncations retain the same weighted bound and converge in
L². This extends the two-variable estimate to both continuous tests,
including functions that vanish at infinity only after weighting. -/
noncomputable section
namespace Critical.Shield.Alarm.Weighted
open FixedMass PAM4D MeasureTheory Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

def BoundedTest (u : EuclideanRealL2) (A : ℝ) : Prop :=
  ∃ g : C(Coordinates 4,ℝ), ⇑u =ᵐ[volume] g ∧ ∀ x, (1+‖x‖)^12*‖g x‖ ≤ A

def CompactTest (u : EuclideanRealL2) (A : ℝ) : Prop :=
  ∃ g : C(Coordinates 4,ℝ), HasCompactSupport (g : Coordinates 4 → ℝ) ∧
    ⇑u =ᵐ[volume] g ∧ ∀ x, (1+‖x‖)^12*‖g x‖ ≤ A

theorem truncate {u : EuclideanRealL2} {A : ℝ} (hu : BoundedTest u A) :
    ∃ r : ℕ → EuclideanRealL2, Tendsto r atTop (𝓝 u) ∧ ∀ n, CompactTest (r n) A := by
  obtain ⟨g,hg,hA⟩ := hu
  let ψ (n : ℕ) (x : Coordinates 4) := min 1 (max 0 ((n:ℝ)+1-‖x‖))
  have hψ (n : ℕ) (x : Coordinates 4) : ψ n x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  let f (n : ℕ) (x : Coordinates 4) := ψ n x * g x
  have hf (n : ℕ) : Continuous (f n) := by
    exact (continuous_const.min (continuous_const.max
      (continuous_const.sub continuous_norm))).mul g.continuous
  have hc (n : ℕ) : HasCompactSupport (f n) := by
    apply (isCompact_closedBall (0 : Coordinates 4) ((n:ℝ)+1)).of_isClosed_subset
      (isClosed_tsupport _)
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! h
    exact hx (by simp [f,ψ,max_eq_left (sub_nonpos.mpr h.le)])
  let r (n : ℕ) := rareContinuousCompactLp (f n) (hf n) (hc n)
  have he (n : ℕ) : ⇑(r n) =ᵐ[volume] f n := rareContinuousCompactLp_coe _ _ _
  refine ⟨r,?_,fun n => ⟨⟨f n,hf n⟩,hc n,he n,fun x => ?_⟩⟩
  · let F (n : ℕ) (x : Coordinates 4) := ‖(r n-u) x‖^2
    have hF (n : ℕ) : AEStronglyMeasurable (F n) volume :=
      ((Lp.stronglyMeasurable (r n-u)).norm.measurable.pow_const 2).aestronglyMeasurable
    have heq (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
        F n x = ‖(ψ n x-1) * u x‖^2 := by
      filter_upwards [he n,hg,Lp.coeFn_sub (r n) u] with x hn hx hd
      dsimp only [F]
      rw [hd,Pi.sub_apply,hn,hx,sub_mul,one_mul]
    have hbound (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖F n x‖ ≤ ‖u x‖^2 := by
      filter_upwards [heq n] with x hx
      rw [hx,Real.norm_of_nonneg (sq_nonneg _),norm_mul]
      have h₀ : ‖ψ n x-1‖ ≤ 1 := by
        rw [Real.norm_eq_abs,abs_le]
        constructor <;> linarith only [(hψ n x).1,(hψ n x).2]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)).trans_eq (one_mul _)) _
    have hpt : ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
        Tendsto (fun n => F n x) atTop (𝓝 0) := by
      filter_upwards [ae_all_iff.2 heq] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)]
        with n hn
      have hh : ψ n x = 1 :=
        min_eq_left ((show (1:ℝ) ≤ (n:ℝ)+1-‖x‖ by linarith).trans (le_max_right _ _))
      simp [hx n,hh]
    have hi : Integrable (fun x : Coordinates 4 => ‖u x‖^2) volume :=
      (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
    have hconv := tendsto_integral_of_dominated_convergence _ hF hi hbound hpt
    simp only [integral_zero] at hconv
    have hd (n : ℕ) : dist (r n) u = Real.sqrt (∫ x, F n x) := by
      rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (r n-u)),← real_inner_self_eq_norm_sq,
        MeasureTheory.L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
      rfl
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.sqrt_zero,← hd] using hconv.sqrt
  · change (1+‖x‖)^12*‖ψ n x*g x‖ ≤ A
    rw [norm_mul,Real.norm_of_nonneg (hψ n x).1]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (hψ n x).2 (norm_nonneg _)).trans_eq (one_mul _))
      (by positivity)).trans (hA x)

theorem passage {E : EuclideanRealL2 → EuclideanRealL2 → ℝ}
    (h₁ : ∀ v, Continuous (fun u => E u v)) (h₂ : ∀ u, Continuous (E u))
    {A B C : ℝ} (h : ∀ u v, CompactTest u A → CompactTest v B → ‖E u v‖ ≤ C)
    (u v : EuclideanRealL2) (hu : BoundedTest u A) (hv : BoundedTest v B) :
    ‖E u v‖ ≤ C := by
  obtain ⟨r,hr,hc⟩ := truncate hu
  obtain ⟨s,hs,hd⟩ := truncate hv
  refine le_of_tendsto (((h₁ v).tendsto _).comp hr).norm (.of_forall fun n => ?_)
  exact le_of_tendsto (((h₂ (r n)).tendsto _).comp hs).norm
    (.of_forall fun k => h (r n) (s k) (hc n) (hd k))

end Critical.Shield.Alarm.Weighted