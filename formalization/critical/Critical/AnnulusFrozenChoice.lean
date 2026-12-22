import Critical.AnnulusFrozenOrder

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenChoiceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

theorem Above.reading (h : Above a b) (ht : 0 < t) (hd : 0 < δ)
    {A : Readout.Hamiltonian} (hg : Screen.Lower a (Screen.form A) t δ)
    (S : Set UnitTorus) (p : UnitTorusL2) :
    Local.reading b A t S p ≤ Local.reading a A t S p := by
  refine div_le_div_of_nonneg_right (csSup_le ⟨0,Local.zero b A t S p⟩ ?_) ht.le
  rintro _ ⟨u,hu,rfl⟩
  exact (sub_le_sub le_rfl (h.level ht _ u)).trans (Local.test S p ht hd hg hu)

theorem Above.score (h : Above a b) (ht : 0 < t) (hd : 0 < δ)
    (r : Probes) (q : Sample Z) {z : Z} (hg : Screen.Lower a (Screen.form (q.A z)) t δ)
    (R : ℝ) (x : UnitTorus) : r.run q b t R z x ≤ r.run q a t R z x := by
  refine (score_shift _ _ (a := 0) ?_).trans_eq (add_zero _)
  intro k
  rw [add_zero]
  exact h.reading ht hd hg (testing R x) (r.p k x)

theorem Above.ray (h : Above a b) (ht : 0 < t) {c : ℝ} (hc : 0 < c)
    {F : Screen.Form} {S : Set UnitTorus} (h₀ : c ≤ Screen.rayleigh a F t S) :
    c ≤ Screen.rayleigh b F t S := by
  let V (d : HeatSymbol) : Set ℝ := {y | ∃ u, Screen.Supported u S ∧ 0 < Screen.mass u ∧
    y = t * Screen.level d F t u / Screen.mass u}
  change c ≤ sInf (V a) at h₀
  have hn : (V a).Nonempty := by
    apply Classical.byContradiction
    intro h'
    rw [Set.not_nonempty_iff_eq_empty.mp h',Real.sInf_empty] at h₀
    exact not_le_of_gt hc h₀
  have hb : BddBelow (V a) := by
    apply Classical.byContradiction
    intro h'
    rw [Real.sInf_of_not_bddBelow h'] at h₀
    exact not_le_of_gt hc h₀
  obtain ⟨_,u,hs,hm,rfl⟩ := hn
  change c ≤ sInf (V b)
  refine le_csInf ⟨_,u,hs,hm,rfl⟩ ?_
  rintro _ ⟨v,hv,hv',rfl⟩
  refine (h₀.trans (csInf_le hb ⟨_,hv,hv',rfl⟩)).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.level ht F v) ht.le) hv'.le

/-- On physical samples the minimum is redundant. It preserves the trigger
implication on arbitrary samples before a lower gap has been established. -/
def guarded (v : Probes) (q : Sample Z) (a b : HeatSymbol) (ht : 0 < t)
    (w R H δ : ℝ) : Choice Z where
  F z y := decision H δ (min (v.run q a t R z y) (v.run q b t R z y))
    (Screen.rayleigh b (Screen.form (q.A z)) t (testing w y))
  measurable := by
    have hu := (first_smooth H).continuous.measurable.comp
      ((v.run_measurable q a t R).min (v.run_measurable q b t R))
    have hv := (second_smooth δ).continuous.measurable.comp (rayleigh_measurable q b ht w)
    exact hu.add ((measurable_const.sub hu).mul hv)
  range _ _ := decision_range _ _ _ _

variable (v : Probes) (q : Sample Z) (ht : 0 < t) (w R H : ℝ)

theorem guarded_silent (ha : Above a b) (hd : 0 < δ) (hH : 0 < H)
    (z : Z) (y : UnitTorus) (hy : v.run q a t R z y ≤ H)
    (hr : 6*δ ≤ Screen.rayleigh a (Screen.form (q.A z)) t (testing w y)) :
    (guarded v q a b ht w R H δ).F z y = 0 :=
  decision_zero hH hd ((min_le_left _ _).trans hy) (ha.ray ht (by positivity) hr)

theorem guarded_eq (ha : Above a b) (hd : 0 < δ) (z : Z)
    (hg : Screen.Lower a (Screen.form (q.A z)) t δ) :
    (guarded v q a b ht w R H δ).F z = (v.choice q b ht w R H δ).F z := by
  funext y
  simp only [guarded,Probes.choice,min_eq_right (ha.score ht hd v q hg R y)]

end Critical.Shield.Frozen

