import Critical.JointOffTape

/-! Transfer from the log-Laplace inequalities to the exact
independence and approximation used for conditional selection. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
set_option maxHeartbeats 470000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {L : ℕ → ℝ} {M H D ε : ℝ} {F G X : ℕ → Z → ℝ} {A : ℕ → Set Z}

def tail (ε : ℝ) (X : Z → ℝ) := {ω | ε < |X ω|}

def Proxy (μ : Measure Z) (A : Set Z) (X F G : Z → ℝ) (ε : ℝ) : Prop :=
  ∃ (Y G' : Z → ℝ), IdentDistrib X F μ μ ∧ IdentDistrib G' G μ μ ∧
    IndepSet A (tail ε Y) μ ∧ ∀ ω, |(X ω-Y ω)-G' ω| ≤ ε/4

theorem cost (hl : Tendsto L atTop atTop) (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hH : 0 ≤ H) (he : Real.sqrt (2*H*(M*D)) < ε)
    (h : Screened (fun _ => μ) F L M D) :
    Cheap μ L H (fun n => tail ε (F n)) := by
  obtain ⟨b,hb,ht⟩ := eventually_twoSided_exponent_gt_cost (fun _ => μ) L hl F hH
    (mul_nonneg hm hd) he (fun n _ => (h.cell n).integrable _)
    (fun θ _ hη => h.mgf_bound hl hm hd θ hη)
  refine ⟨b,hb,?_⟩
  filter_upwards [ht] with n hn
  have hsub : tail ε (F n) ⊆ {ω | ε ≤ |F n ω|} := fun ω hw => (show ε < |F n ω| from hw).le
  refine (measureReal_mono (μ := μ) hsub).trans ?_
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hn

omit [IsProbabilityMeasure μ] in
theorem tail_same {X F : Z → ℝ} (h : IdentDistrib X F μ μ) (ε : ℝ) :
    μ.real (tail ε X) = μ.real (tail ε F) :=
  congrArg ENNReal.toReal (h.measure_mem_eq
    (show MeasurableSet {x : ℝ | ε < |x|} from measurableSet_lt measurable_const measurable_id.abs))

theorem transfer (hl : Tendsto L atTop atTop) (hH : 0 ≤ H) (he : 0 < ε)
    (hf : Cheap μ L 0 (fun n => tail (ε/4) (F n)))
    (hg : Cheap μ L H (fun n => tail (ε/4) (G n)))
    (hp : ∀ᶠ n in atTop, Proxy μ (A n) (X n) (F n) (G n) ε) :
    ∃ Y : ℕ → Z → ℝ,
      Cheap μ L H (fun n => {ω | ε < |X n ω-Y n ω|}) ∧
      Cheap μ L 0 (fun n => tail ε (Y n)) ∧ ∀ᶠ n in atTop, IndepSet (A n) (tail ε (Y n)) μ := by
  classical
  have aux (n) : ∃ Y G' : Z → ℝ, Proxy μ (A n) (X n) (F n) (G n) ε →
      IdentDistrib (X n) (F n) μ μ ∧ IdentDistrib G' (G n) μ μ ∧
      IndepSet (A n) (tail ε Y) μ ∧ ∀ ω, |(X n ω-Y ω)-G' ω| ≤ ε/4 := by
    by_cases h : Proxy μ (A n) (X n) (F n) (G n) ε
    · obtain ⟨Y,G',hh⟩ := h
      exact ⟨Y,G',fun _ => hh⟩
    exact ⟨0,0,fun h' => (h h').elim⟩
  choose Y G' hY using aux
  obtain ⟨b,hb,ht⟩ := hf
  obtain ⟨c,hc,hu⟩ := hg
  let d := min b c /2
  have hd : 0 < d := half_pos (lt_min hb (hH.trans_lt hc))
  refine ⟨Y,⟨c,hc,?_⟩,⟨d,hd,?_⟩,hp.mono fun n hn => (hY n hn).2.2.1⟩
  · filter_upwards [hp,hu] with n hn h₀
    obtain ⟨_,hg,_,hh⟩ := hY n hn
    rw [← tail_same hg] at h₀
    refine le_trans (measureReal_mono ?_) h₀
    intro ω hω
    change ε < |X n ω-Y n ω| at hω
    change ε/4 < |G' n ω|
    linarith only [he,hω,hh ω,abs_sub_abs_le_abs_sub (X n ω-Y n ω) (G' n ω)]
  · filter_upwards [hp,ht,hu,hl.eventually_ge_atTop (0:ℝ),
      (hl.const_mul_atTop hd).eventually_ge_atTop (Real.log 2)] with n hn h₀ h₁ h₂ h₃
    obtain ⟨hf,hg,_,hh⟩ := hY n hn
    rw [← tail_same hf] at h₀
    rw [← tail_same hg] at h₁
    have hs : tail ε (Y n) ⊆ tail (ε/4) (X n) ∪ tail (ε/4) (G' n) := by
      intro ω hω
      simp only [tail,mem_setOf_eq,mem_union] at hω ⊢
      by_contra! hfail
      have hw : |X n ω-Y n ω| ≤ ε/2 := by
        linarith only [hh ω,hfail.2,abs_sub_abs_le_abs_sub (X n ω-Y n ω) (G' n ω)]
      rw [abs_sub_comm] at hw
      linarith only [he,hw,hω,hfail.1,abs_sub_abs_le_abs_sub (Y n ω) (X n ω)]
    refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
      ((add_le_add h₀ h₁).trans ?_))
    have hx (x : ℝ) (hx : min b c ≤ x) :
        Real.exp (-x*L n) ≤ Real.exp (-(2*d)*L n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold d; linarith only [hx]) h₂)
    refine (add_le_add (hx b (min_le_left _ _)) (hx c (min_le_right _ _))).trans ?_
    rw [← two_mul]
    conv_lhs => lhs; rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [h₃])

end Critical.Shield.Alarm.OffBall

