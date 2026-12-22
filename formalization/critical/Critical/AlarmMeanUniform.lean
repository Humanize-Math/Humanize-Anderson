import Critical.AlarmMeanPrimitive

/-! Selection of one vanishing error bound for the full piecewise
mean and variance system, including the moving terminal cutoff. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained
variable (r : v.Retained)

theorem matched_uniform (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1))
    (ha : ∀ᶠ n in atTop, (b n).p.a.ω = matrixSymbol (G n)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ e n ∧
      (step n).Matched (coefficient (G n)) (e n) := by
  have hc : Tendsto (fun n => coefficient (G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp hG).const_mul (2*Real.pi^2))
  have hd : Tendsto (fun n => loop (coefficient (G n))) atTop (𝓝 continuum) := by
    have hu := (hc.const_mul 8).inv₀ (by positivity)
    simpa only [loop,continuum,one_div,show 8*(2*Real.pi^2) = 16*Real.pi^2 by ring] using hu
  let F (n : ℕ) (x : ℝ) :=
    |normalized (b n).p.a (radiusTime x)-loop (coefficient (G n))|
  have he (x : ℕ → ℝ) (hx : ∀ n, radiusTime (x n) ≤ (b n).cut) :
      Tendsto (fun n => F n (x n)) atTop (𝓝 0) := by
    have hp := moving_trace hG ha (squeeze_zero (fun _ => (Mass.pos _).le) hx
      (cut_zero step h hl)) zero_lt_one
    simpa only [one_mul,sub_self,abs_zero] using (hp.sub hd).abs
  obtain ⟨e,he',hh⟩ := Mass.uniform (P := fun n t => radiusTime t ≤ (b n).cut) (F := F)
    (fun n => ⟨(step n).logRadius ((step n).k+1),(step n).below_cut le_rfl le_rfl⟩)
    (fun _ _ => abs_nonneg _) he
  refine ⟨e,he',?_⟩
  filter_upwards [hh,hc.eventually (le_mem_nhds (by nlinarith only [Real.two_le_pi] :
    2 < 2*Real.pi^2))] with n hn hu
  refine ⟨hn.1,?_,hn.2⟩
  have hp : 1 ≤ 8*coefficient (G n) := by linarith only [hu]
  rw [loop,abs_of_pos (one_div_pos.mpr (zero_lt_one.trans_le hp))]
  exact (div_le_one (zero_lt_one.trans_le hp)).mpr hp

theorem cut_small (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop) :
    ∀ᶠ n in atTop, (b n).cut ≤ 1/length b n := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 β q.setup.beta).comp hl
  simp only [Function.comp_def,Real.rpow_one] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with n hn
  have hj : (step n).k + 1 ≤ (b n).p.r.k := (step n).prior.trans_lt (b n).inside
  refine (step n).next.le.trans (((b n).p.r.last _ hj).trans ?_)
  rw [le_div_iff₀' (b n).p.i.length_pos]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by change -2*β*(b n).p.N ≤ -β*(b n).p.i.length
        linarith only [mul_le_mul_of_nonneg_left (h n).high q.setup.beta.le]))
      (b n).p.i.length_pos.le).trans hn

theorem notch_uniform (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop) :
    ∀ᶠ n in atTop, ∀ {H : ℝ}, 0 ≤ H → 12*H ≤ 1 → 1/length b n ≤ H →
      Mass.rate 2 0 (length b n) ≤ H → (step n).Tensors H → (step n).Notches H := by
  filter_upwards [hl.eventually (mean_window W φ m L B),
    hl.eventually (jump_window W φ m L B)] with n hu hv
  intro H hh hH h₁ h₂ d j hj
  have hp := (b n).p.i.length_pos
  have h₀ : H ≤ 12*H := by linarith only [hh]
  constructor
  · refine (hu _ (h n) rfl j hj).trans ?_
    have he := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (h₁.trans h₀) hp.le) hp.le
    exact le_trans (le_of_eq (by ring)) he
  · have hb := (d.size j hj.le _ ((step n).incoming hj)).2
    have hq := (hb.trans (coarse_small (h n).regular.large.le hh)).trans (h₀.trans hH)
    refine ((step n).insertion (h n) hj (hv _ (h n) rfl (le_refl 2) 0 j hj hq)).trans ?_
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (h₂.trans h₀) hp.le) hp.le

end Visit.Retained
end Critical.Shield.Alarm
