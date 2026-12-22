import PaperAlignment.ShapeAlarmWindow

/-! Uniform variance and integrated estimates on retained intervals. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmMassUniformN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained

theorem vary_cut_zero (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W (χ n) L B) (hl : Tendsto (length b) atTop atTop) :
    Tendsto (fun n => (b n).cut) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (b n).positive.le) ?_
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hl.const_mul_atTop q.setup.beta))
  intro n
  have hj : (step n).k + 1 ≤ (b n).p.r.k := (step n).prior.trans_lt (b n).inside
  exact (step n).next.le.trans (((b n).p.r.last _ hj).trans (Real.exp_le_exp.mpr
    (by change -2*β*(b n).p.N ≤ -(β*(b n).p.i.length)
        linarith only [mul_le_mul_of_nonneg_left (h n).high q.setup.beta.le])))

theorem vary_edge_uniform (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W (χ n) L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1))
    (ha : ∀ᶠ n in atTop, (b n).p.a.ω = matrixSymbol (G n)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ e n ∧
      ∀ x : ℝ, radiusTime x ≤ (b n).cut →
      edgeError (b n).p.a x (coefficient (G n)) ≤ e n := by
  refine Mass.uniform (fun n => ⟨(step n).logRadius ((step n).k+1),
    (step n).below_cut le_rfl le_rfl⟩) (fun n t => by unfold edgeError; positivity) ?_
  intro x hx
  exact edge_error_limit hG ha (squeeze_zero (fun _ => (Mass.pos _).le) hx (vary_cut_zero step h hl))

end Visit.Retained
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmMeanUniformN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained
variable (r : v.Retained)

theorem vary_matched_uniform (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W (χ n) L B) (hl : Tendsto (length b) atTop atTop)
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
      (vary_cut_zero step h hl)) zero_lt_one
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

theorem vary_cut_small (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W (χ n) L B) (hl : Tendsto (length b) atTop atTop) :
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

theorem vary_notch_uniform (step : ∀ n, (b n).Retained)
    (hχ : OnSegment χ φ ψ)
    (h : ∀ n, (b n).p.Origin W (χ n) L B) (hl : Tendsto (length b) atTop atTop) :
    ∀ᶠ n in atTop, ∀ {H : ℝ}, 0 ≤ H → 12*H ≤ 1 → 1/length b n ≤ H →
      Mass.rate 2 0 (length b n) ≤ H → (step n).Tensors H → (step n).Notches H := by
  filter_upwards [hl.eventually (vary_mean_window W φ ψ m L B),
    hl.eventually (vary_jump_window W φ ψ m L B)] with n hu hv
  intro H hh hH h₁ h₂ d j hj
  have hp := (b n).p.i.length_pos
  have h₀ : H ≤ 12*H := by linarith only [hh]
  constructor
  · refine (hu (hχ n) _ (h n) rfl j hj).trans ?_
    have he := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (h₁.trans h₀) hp.le) hp.le
    exact le_trans (le_of_eq (by ring)) he
  · have hb := (d.size j hj.le _ ((step n).incoming hj)).2
    have hq := (hb.trans (coarse_small (h n).regular.large.le hh)).trans (h₀.trans hH)
    refine ((step n).insertion (h n) hj (hv (hχ n) _ (h n) rfl (le_refl 2) 0 j hj hq)).trans ?_
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (h₂.trans h₀) hp.le) hp.le

end Visit.Retained
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmMassSmoothN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

theorem MassData.vary_of_smooth (step : ∀ n, (b n).Retained)
    (hχ : OnSegment χ φ ψ)
    (h : ∀ n, (b n).p.Origin W (χ n) L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1)) (A : ℝ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      (∃ c, (b n).p.Born W (χ n) L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).Bulk (coefficient (G n)) (e n/length b n)) :
    MassData step := by
  obtain ⟨K₀,h₀⟩ := Visit.Retained.vary_initial_window W φ ψ m L B A
  have hj := Visit.Retained.vary_jump_window W φ ψ m L B
  let K := max K₀ 2
  let r := fun n => Mass.rate K 4 (length b n)
  let H := fun n => max (r n) (e n)
  have hh : Tendsto H atTop (𝓝 0) := by
    simpa only [H,r,max_self,Function.comp_def] using (((Mass.rate_zero K 4).comp hl).max he)
  have h₁ := hh.const_mul (5+q.setup.loss.K)
  rw [mul_zero] at h₁
  have h₂ : Tendsto (fun n => coefficient (G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp hG).const_mul (2*Real.pi^2))
  have hb := q.setup.beta
  refine ⟨G,_,hG,h₁,?_⟩
  filter_upwards [hc,hl.eventually h₀,hl.eventually hj,
    hl.eventually (eventually_ge_atTop (600/β)),
    h₁.eventually (gt_mem_nhds (by positivity : 0 < β/2400)),
    h₂.eventually (lt_mem_nhds (by nlinarith only [Real.two_le_pi] : 2 < 2*Real.pi^2)),
    h₂.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn hi hj' hu hH ha ha'
  obtain ⟨hx,⟨c,hc',hc₀⟩,hs⟩ := hn
  have hp : 0 < length b n := (b n).p.i.length_pos
  have h₃ : r n/length b n ≤ H n/length b n :=
    div_le_div_of_nonneg_right (le_max_left _ _) hp.le
  have h₄ : e n/length b n ≤ H n/length b n :=
    div_le_div_of_nonneg_right (le_max_right _ _) hp.le
  have h₅ := Visit.Retained.strength_bound (h n) (le_of_lt ha') hx
  have h₆ : coefficient (G n) ≤ 100 :=
    (le_of_lt ha').trans (by nlinarith only [Real.pi_le_four,Real.pi_pos])
  let d := (step n).dynamics (coefficient (G n)) (h n)
  refine ⟨hx,d,?_⟩
  have ht : d.run.Costs (H n/length b n) (length b n) := by
    refine (step n).continuation (h n) (le_of_lt ha) h₆ hx hu (le_of_lt hH)
      ?_ ?_ (hs.mono h₄)
    · obtain ⟨d₀,ρ,hρ,hh'⟩ := hi (hχ n) (step n) (h n) hc' rfl h₅ hc₀
        (le_max_left K₀ 2) (le_refl 4)
      exact ⟨d₀,ρ,hρ,hh'.trans (mul_le_mul_of_nonneg_left h₃ hρ.le)⟩
    · intro j hz hq
      obtain ⟨d₀,ρ,hρ,hh'⟩ := hj' (hχ n) (step n) (h n) rfl (le_max_right K₀ 2) 4 j hz hq
      exact ⟨d₀,ρ,hρ,hh'.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right h₃ hp.le) hρ.le)⟩
  refine (mul_le_mul_of_nonneg_left (d.cost (h n) ht) hp.le).trans_eq ?_
  change length b n * ((5+q.setup.loss.K)*(H n/length b n)) =
    (5+q.setup.loss.K)*H n
  rw [mul_left_comm,mul_div_cancel₀ _ hp.ne']

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmMassGuardedN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

theorem MassData.vary_of_guarded (step : ∀ n, (b n).Retained)
    (hχ : OnSegment χ φ ψ)
    (h : ∀ n, (b n).p.Origin W (χ n) L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1)) (A : ℝ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      (∃ c, (b n).p.Born W (χ n) L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).Guarded (coefficient (G n)) (e n/length b n)) :
    MassData step := by
  obtain ⟨K₀,h₀⟩ := Visit.Retained.vary_initial_window W φ ψ m L B A
  have hj := Visit.Retained.vary_jump_window W φ ψ m L B
  let K := max K₀ 2
  let r := fun n => Mass.rate K 4 (length b n)
  let H := fun n => max (r n) (e n)
  have hh : Tendsto H atTop (𝓝 0) := by
    simpa only [H,r,max_self,Function.comp_def] using (((Mass.rate_zero K 4).comp hl).max he)
  have h₁ := hh.const_mul (5+q.setup.loss.K)
  rw [mul_zero] at h₁
  have h₂ : Tendsto (fun n => coefficient (G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp hG).const_mul (2*Real.pi^2))
  have hb := q.setup.beta
  refine MassData.vary_of_smooth step hχ h hl hG A hh ?_
  filter_upwards [hc,hl.eventually h₀,hl.eventually hj,
    hl.eventually (eventually_ge_atTop (1200/β)),
    h₁.eventually (gt_mem_nhds (by positivity : 0 < β/2400)),
    h₂.eventually (lt_mem_nhds (by nlinarith only [Real.two_le_pi] : 2 < 2*Real.pi^2)),
    h₂.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn hi hj' hu hH ha ha'
  obtain ⟨hx,⟨c,hc',hc₀⟩,hs⟩ := hn
  have hp : 0 < length b n := (b n).p.i.length_pos
  have h₃ : r n/length b n ≤ H n/length b n :=
    div_le_div_of_nonneg_right (le_max_left _ _) hp.le
  have h₄ : e n/length b n ≤ H n/length b n :=
    div_le_div_of_nonneg_right (le_max_right _ _) hp.le
  have h₅ := Visit.Retained.strength_bound (h n) (le_of_lt ha') hx
  have h₆ : coefficient (G n) ≤ 100 :=
    (le_of_lt ha').trans (by nlinarith only [Real.pi_le_four,Real.pi_pos])
  refine ⟨hx,⟨c,hc',hc₀⟩,?_⟩
  refine (step n).provisional (h n) (le_of_lt ha) h₆ hx hu (le_of_lt hH)
    ?_ ?_ (hs.mono h₄)
  · obtain ⟨d₀,ρ,hρ,hh'⟩ := hi (hχ n) (step n) (h n) hc' rfl h₅ hc₀
      (le_max_left K₀ 2) (le_refl 4)
    exact ⟨d₀,ρ,hρ,hh'.trans (mul_le_mul_of_nonneg_left h₃ hρ.le)⟩
  · intro j hz hq
    obtain ⟨d₀,ρ,hρ,hh'⟩ := hj' (hχ n) (step n) (h n) rfl (le_max_right K₀ 2) 4 j hz hq
    exact ⟨d₀,ρ,hρ,hh'.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h₃ hp.le) hρ.le)⟩

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmMassRandomN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

theorem MassData.vary_of_random (step : ∀ n, (b n).Retained)
    (hχ : OnSegment χ φ ψ)
    (h : ∀ n, (b n).p.Origin W (χ n) L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1)) (A : ℝ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      (b n).p.a.ω = matrixSymbol (G n) ∧
      (∃ c, (b n).p.Born W (χ n) L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).RandomTerms (coefficient (G n)) (e n)) :
    MassData step := by
  obtain ⟨d,hd,h₀⟩ := Visit.Retained.vary_edge_uniform step h hl hG (hc.mono fun _ hh => hh.2.1)
  have ht := ((he.const_mul 6).max (he.const_mul (12*(1200/β)))).max
    (hd.const_mul (3*(1200/β)^2))
  simp only [mul_zero,max_self] at ht
  refine MassData.vary_of_guarded step hχ h hl hG A ht ?_
  filter_upwards [hc,h₀] with n hn hd'
  exact ⟨hn.1,hn.2.2.1,hn.2.2.2.guarded hd'.1 hd'.2 ((le_max_left _ _).trans
    (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)⟩

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmMeanTensorsN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

theorem MassData.vary_of_tensors (step : ∀ n, (b n).Retained)
    (hχ : OnSegment χ φ ψ)
    (h : ∀ n, (b n).p.Origin W (χ n) L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1)) (A : ℝ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      (b n).p.a.ω = matrixSymbol (G n) ∧
      (∃ c, (b n).p.Born W (χ n) L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).Tensors (e n)) :
    MassData step := by
  obtain ⟨d,hd,h₀⟩ := Visit.Retained.vary_matched_uniform step h hl hG (hc.mono fun _ hh => hh.2.1)
  let H := fun n => max (max (e n) (d n)) (max (1/length b n) (Mass.rate 2 0 (length b n)))
  have ht : Tendsto H atTop (𝓝 0) := by
    simpa only [H,max_self,Function.comp_def,one_div] using
      ((he.max hd).max (hl.inv_tendsto_atTop.max ((Mass.rate_zero 2 0).comp hl)))
  have hu := ht.const_mul 12
  rw [mul_zero] at hu
  have hv := hu.const_mul (meanScale q.setup.loss.K (1200/β))
  rw [mul_zero] at hv
  refine MassData.vary_of_random step hχ h hl hG A hv ?_
  filter_upwards [hc,h₀,Visit.Retained.vary_cut_small step h hl,
    hu.eventually (ge_mem_nhds zero_lt_one),Visit.Retained.vary_notch_uniform step hχ h hl]
    with n hn hd' h₁ h₂ h₃
  have hh : e n ≤ H n := (le_max_left _ _).trans (le_max_left _ _)
  have he' : d n ≤ H n := (le_max_right _ _).trans (le_max_left _ _)
  have hp := hd'.1.trans he'
  have ha := hn.2.2.2.mono hh
  have hm : (step n).Matched (coefficient (G n)) (H n) :=
    ⟨hd'.2.1,fun x hx => (hd'.2.2 x hx).trans he'⟩
  have hj : (step n).Notches (H n) :=
    h₃ hp h₂ ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) ha
  exact ⟨hn.1,hn.2.1,hn.2.2.1,ha.random (h n) hp h₂ hm hj h₁⟩

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmAnchoredN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}


def VaryAnchors (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop :=
  ∃ A : ℝ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W (χ n) L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).Anchored (e n)

theorem VaryAnchors.mass {step : ∀ n, (b n).Retained} (d : VaryAnchors W χ L B step) (hχ : OnSegment χ φ ψ)
    (h : ∀ n, (b n).p.Origin W (χ n) L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1))
    (ha : ∀ n, (b n).p.a.ω = matrixSymbol (G n))
    (hx : ∀ n, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n-1) :
    MassData step := by
  obtain ⟨A,e,he,hd⟩ := d
  have hv := he.const_mul 32
  rw [mul_zero] at hv
  obtain ⟨R,hR,ht⟩ := scalar_small
  refine MassData.vary_of_tensors step hχ h hl hG A hv ?_
  filter_upwards [hd,(Visit.Retained.vary_cut_zero step h hl).eventually (ge_mem_nhds hR)] with n hn hu
  exact ⟨hx n,ha n,hn.1,hn.2.tensors (h n) (fun _ hy => ht _ (Mass.pos _) (hy.trans hu))⟩

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)

set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {M : ℝ}

theorem Visit.Retained.vary_mass (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W (χ n) L B) (hl : Tendsto (length b) atTop atTop)
    (hm : Tendsto (margin b) atTop (𝓝 M)) (hp : 0 < M) (d : MassData step) :
    Tendsto (fun n => length b n * ProbabilityTheory.variance
      (Kernel.constant (step n).effective) (law P : Measure (Space Ω))) atTop (𝓝 (variance M)) := by
  refine from_data step (fun n => ?_) hl hm hp d
  have hx : |(b n).p.x| ≤ 2*β/1000 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hz,he⟩ := h n
    rw [he]
    exact hz
  linarith only [q.short,(abs_le.mp hx).2]

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmGainN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B α : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

theorem Visit.Retained.vary_uniform (step : ∀ n, (b n).Retained)
    (hχ : OnSegment χ φ ψ)
    (h : ∀ n, (b n).p.Origin W (χ n) L B) (hp : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop)
    {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) (hα : 0 < α) (he : Tendsto u atTop (𝓝 α))
    (hd : DiagonalTail (α/2) (2*α)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n in atTop,
      weighted_integral (law P : Measure (Space Ω)) (step n).effective
        (mul_pos (hu n) (b n).positive) (length b n^(-20:ℝ)*(b n).radius) ≤ H := by
  obtain ⟨C,γ,hC,hγ,hM⟩ := segment_mixing W φ ψ m L B hα hd
  obtain ⟨D,hD,hI⟩ := integrated_mixing hγ hC
  have hh : ∀ᶠ n in atTop, u n ∈ Set.Icc (α/2) (2*α) :=
    he.eventually (Icc_mem_nhds (by linarith) (by linarith))
  refine ⟨D,hD,?_⟩
  filter_upwards [hl.eventually hM,hh] with n hm hi
  let v := b n
  let z := step n
  have hc : v.p.Blended P (hu n) C γ := by
    obtain ⟨t₀,ht₀,heq⟩ := hχ n
    have hor := h n
    rw [heq] at hor
    suffices ∀ p : Course (Space Ω) m, p.Origin W (segment φ ψ t₀ ht₀) L B → length b n = p.i.length →
        p.Blended P (hu n) C γ from this _ hor rfl
    rintro p ⟨N,i,c,x,G,hG,hs,r,fit,start,hp,hm',_,rfl⟩ he'
    exact hm ht₀ (x := x) hG hs r fit start hp hm' he' (hu n) hi
  have ha (l) (hl : l < z.k) (i) :
      (law P : Measure (Space Ω)).real (v.p.site l i).event ≤
        Real.exp (-(β/2)*v.p.i.length) := by
    have hh := v.prior_cost (h n).regular l (hl.trans_le z.prior) i
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  have hw := mul_pos (Real.rpow_pos_of_pos v.p.i.length_pos (-20)) v.radius_pos
  obtain ⟨k⟩ := z.physical_kernel (h n) hp (mul_pos (hu n) v.positive)
  exact hI k hw (hc z.k (z.prior.trans_lt v.inside) hw z.start z.next.le ha z.stage k)

end Critical.Shield.Alarm
end
