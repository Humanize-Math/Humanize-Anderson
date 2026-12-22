import Critical.MeanCourse

/-! Continuation with a moving smoothing time. Only continuity at
fixed smoothing time and contraction when that time increases are used. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass Alarm Alarm.Mass Alarm.Mass.Force Set Filter MeasureTheory Topology
set_option maxHeartbeats 260000

theorem crossing {a b k : ℝ} (hab : a ≤ b) (F : ℝ → ℝ → ℝ)
    (hc : ∀ t, Continuous (fun s => F s t)) (hm : ∀ s, Antitone (F s))
    (ha : F a a ≤ k) (hh : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, F s s ≤ k) → F t t < k) :
    F b b ≤ k := by
  let S := {t : ℝ | ∀ s ∈ Icc a b, s < t → F s s ≤ k}
  have hclosed : IsClosed S := by
    simp only [S,setOf_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun (_ : s ∈ Icc a b) => ?_
    by_cases h : F s s ≤ k
    · simp [h]
    · simp only [h,imp_false,not_lt]
      exact isClosed_Iic
  have hs : a ∈ S := fun _ h h' => (not_lt.mpr h.1 h').elim
  have he (t : ℝ) (ht : t ∈ Icc a b) (hu : t ∈ S) : ∀ s ∈ Icc a t, F s s ≤ k := by
    intro s h
    rcases h.2.lt_or_eq with h'|rfl
    · exact hu s ⟨h.1,h'.le.trans ht.2⟩ h'
    rcases h.1.eq_or_lt with rfl|hl
    · exact ha
    have hsub : Ico a s ⊆ {y | F y s ≤ k} := by
      intro y hy
      exact (hm y hy.2.le).trans (hu y ⟨hy.1,hy.2.le.trans ht.2⟩ hy.2)
    have hstay := closure_minimal hsub (isClosed_le (hc s) continuous_const)
    rw [closure_Ico hl.ne] at hstay
    exact hstay (right_mem_Icc.mpr hl.le)
  have hand (t : ℝ) (ht : t ∈ S ∩ Ico a b) : S ∈ 𝓝[>] t := by
    have hx : t ∈ Icc a b := ⟨ht.2.1,ht.2.2.le⟩
    have hh' := hh t hx (he t hx ht.1)
    have hloc : ∀ᶠ s in 𝓝 t, F s t < k :=
      (hc t).continuousAt.eventually (gt_mem_nhds hh')
    obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.mp hloc
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [gt_mem_nhds (show t < t+ε by linarith)] with y hy
    intro s hs hsy
    rcases lt_or_ge s t with h|h
    · exact ht.1 s hs h
    refine (hm s h).trans (hδ (y := s) ?_).le
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  have h := (hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hs hand
  exact he b (right_mem_Icc.mpr hab) (h (right_mem_Icc.mpr hab)) b (right_mem_Icc.mpr hab)

variable {Z : Type} [MeasurableSpace Z] {V : ℝ → Z → UnitTorusOperator}

def twoTimes (μ : Measure Z) (V : ℝ → Z → UnitTorusOperator) (s t : ℝ) :=
  radiusTime s * loadAt μ (V s) 1 t

theorem cont_left (μ : Measure Z) [IsProbabilityMeasure μ] (h : Windowed V) (t : ℝ) :
    Continuous (fun s => twoTimes μ V s t) := by
  letI : BorelSpace (Ends (Fin 1)) := ends_borel
  have hc := (Windowed.joint (n := 1) (U := fun s _ => V s) μ (fun _ => h) t).norm
  refine Continuous.mul (show Continuous radiusTime by unfold radiusTime; fun_prop) ?_
  simpa only [setIntegral_univ,loadAt,tensor] using
    continuous_parametric_integral_of_continuous (μ := (volume : Measure (Ends (Fin 1))))
      hc isCompact_univ

theorem mono_right (μ : Measure Z) [IsProbabilityMeasure μ] (h : Windowed V) (s : ℝ) :
    Antitone (twoTimes μ V s) := by
  intro t u he
  exact mul_le_mul_of_nonneg_left ((h.limit s 1).compare μ he) (Mass.pos s).le

end Critical.Shield.Method.MeanPath
