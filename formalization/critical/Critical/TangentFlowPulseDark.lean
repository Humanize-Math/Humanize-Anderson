import Critical.TangentFlowSpaceAccept

/-! A weaker exponential rate and larger polynomial prefactor work at all
larger distances. This permits combining a measured tangent and its ordinary slot. -/
noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory Modes Filter Topology ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance pulseDirectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N c c' d d' s θ A H g : ℝ} {p : Ends}
  {X : (ℕ → Ω) → ℂ} {U : Tap → Slot (ℕ → Ω)}

theorem Window.weaken (h : Window W X p N θ c d s A)
    (hn : 1 ≤ N) (hc : c' ≤ c) (hd : d ≤ d') (hp : 0 ≤ d') :
    Window W X p N θ c' d' s A := by
  have hn' := zero_lt_one.trans_le hn
  have hl := Real.log_nonneg hn
  have hz : zone N d θ s ≤ zone N d' θ s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)
  have he (R : ℝ) (hr : zone N d' θ s ≤ R) :
      A*loss N c d s R ≤ A*loss N c' d' s R := by
    have ha : 0 ≤ A := by linarith only [h.entry.pos]
    have hr' : 0 ≤ R := le_trans (by unfold zone; positivity) hr
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hn hd) (Real.exp_le_exp.mpr ?_)
      (by positivity) (by positivity)) le_rfl) ha
    exact neg_le_neg (mul_le_mul_of_nonneg_right hc (by positivity))
  refine ⟨h.entry,fun R hr hR => (h.long R (hz.trans hr) hR).mono (he R hr),?_⟩
  intro R hr
  obtain ⟨Y,hy,hY,hb⟩ := h.keep R (hz.trans hr)
  exact ⟨Y,hy,hY,hb.mono (he R hr)⟩

def DirectionWindows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (U : Tap → Slot (ℕ → Ω)) (N θ c d s H A : ℝ) : Prop :=
  ∀ p : Ends, Window W (U (sample p)).tangent p N θ c d s (A*H/s^3)

theorem DirectionWindows.openings (h : DirectionWindows W U N θ c d s H A)
    (hn : 1 ≤ N) (hc : c' ≤ c) (hd : d ≤ d') (hp : 0 ≤ d')
    (ho : ∀ p : Ends, Window W (U (sample p)).value p N θ c' d' s (A*g/s^3)) :
    Openings W U N θ c' d' s g H A :=
  ⟨ho,fun p => (h p).weaken hn hc hd hp⟩

end Critical.Tangent.Cubic.Warm
