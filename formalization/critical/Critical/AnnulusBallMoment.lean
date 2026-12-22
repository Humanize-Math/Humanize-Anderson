import Critical.AnnulusEvenSums
import Critical.AnnulusBallTransfer
import Critical.RareBall

/-! A scalar probability price for local events implies a strong
norm estimate for arbitrary Banach-valued variables local to that ball. -/
noncomputable section
namespace Critical.Tangent.Even.Bound
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

private theorem moment_rpow (h : Bound μ p f B) (hp : p ≠ 0) :
    (∫ z, ‖f z‖ ^ (p:ℝ) ∂μ)^(1/(p:ℝ)) ≤ B := by
  simp_rw [Real.rpow_natCast]
  have hi : 0 ≤ ∫ z, ‖f z‖^p ∂μ := integral_nonneg fun _ => by positivity
  refine (Real.rpow_le_rpow hi (h.moment hp) (by positivity)).trans_eq ?_
  rw [←Real.rpow_natCast,←Real.rpow_mul h.pos,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hp : (p:ℝ) ≠ 0),Real.rpow_one]

private theorem restrict_scalar [IsProbabilityMeasure μ] {D : MeasurableSpace α}
    (hd : D ≤ m₀) {δ ε : ℝ} (hdp : 0 < δ)
    (hE : MeasurableSet[m₀] E) (hp : 2 ≤ p) (h : @Bound α V m₀ _ μ p f B)
    (h₂ : @Bound α V m₀ _ μ (2*p) f C) (hm : Measurable[D] (fun z => ‖f z‖))
    (h₀ : ∀ X, MeasurableSet[D] X → μ.real (E ∩ X) ≤ δ*μ.real X+ε) :
    @Bound α V m₀ _ μ p (E.indicator f) ((2*δ)^(1/(p:ℝ))*B + (ε/δ)^(1/(2*(p:ℝ)))*C) := by
  letI : MeasurableSpace α := m₀
  let a := 2*δ
  let X := {z | a < (μ[E.indicator (fun _ => (1:ℝ))|D]) z}
  obtain ⟨hx,hp'⟩ := Shield.Alarm.OffBall.conditional (μ:=μ) (a:=a) hd hE
  have he : μ.real X ≤ ε/δ := by
    have hu := h₀ X hx
    rw [Set.inter_comm] at hu
    change 2*δ*μ.real X ≤ μ.real (X ∩ E) at hp'
    exact (le_div_iff₀ hdp).mpr (by linarith only [hu,hp'])
  have ht := measureReal_nonneg.trans he
  have hn : p ≠ 0 := by omega
  have hn' : 2*p ≠ 0 := by omega
  have hb : 0 ≤ (2*δ)^(1/(p:ℝ))*B + (ε/δ)^(1/(2*(p:ℝ)))*C :=
    add_nonneg (mul_nonneg (by positivity) h.pos) (mul_nonneg (by positivity) h₂.pos)
  have hi : Integrable (fun z => ‖f z‖^(p:ℝ)) μ := by
    simp_rw [Real.rpow_natCast]
    exact h.mem.integrable_norm_pow hn
  have hj : Integrable (fun z => ‖f z‖^(2*(p:ℝ))) μ := by
    rw [show 2*(p:ℝ) = ((2*p:ℕ):ℝ) by simp]
    simp_rw [Real.rpow_natCast]
    exact h₂.mem.integrable_norm_pow hn'
  have hv := rare_ball_condExp (Y:=fun z => ‖f z‖) hd hE (by exact_mod_cast hp : 2 ≤ (p:ℝ))
    (by positivity : 0 ≤ 2*δ) (.of_forall fun _ => norm_nonneg _) hm hi hj he
  have hh : (fun z => ‖E.indicator f z‖) = E.indicator (fun z => ‖f z‖) := by
    funext z
    by_cases hz : z ∈ E <;> simp [hz]
  rw [← hh] at hv
  have hh₂ := h₂ |>.moment_rpow hn'
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hh₂
  have hb' := hv.trans (add_le_add (mul_le_mul_of_nonneg_left (h.moment_rpow hn)
    (by positivity)) (mul_le_mul_of_nonneg_left hh₂ (by positivity)))
  have ht' := h.mem.indicator hE
  refine ⟨hb,ht'.aestronglyMeasurable,?_⟩
  rw [ht'.eLpNorm_eq_integral_rpow_norm (Nat.cast_ne_zero.mpr hn) (by simp), ENNReal.toReal_natCast]
  simp only [one_div] at hb' ⊢
  exact ENNReal.ofReal_le_ofReal hb'

theorem localized [IsProbabilityMeasure μ] {D : MeasurableSpace α}
    (hd : D ≤ m₀) {κ H A : ℝ}
    (hE : MeasurableSet[m₀] E) (hp : 2 ≤ p) (h : @Bound α V m₀ _ μ p f B)
    (h₂ : @Bound α V m₀ _ μ (2*p) f C) (hm : Measurable[D] (fun z => ‖f z‖))
    (h₀ : ∀ X, MeasurableSet[D] X →
      μ.real (E ∩ X) ≤ Real.exp (-κ*A)*μ.real X + Real.exp (-H*A)) :
    @Bound α V m₀ _ μ p (E.indicator f) ((2*Real.exp (-κ*A))^(1/(p:ℝ))*B +
      (Real.exp (-H*A)/Real.exp (-κ*A))^(1/(2*(p:ℝ)))*C) :=
  by
  letI : MeasurableSpace α := m₀
  exact restrict_scalar hd (Real.exp_pos _) hE hp h h₂ hm h₀

end Critical.Tangent.Even.Bound

