import Critical.AnnulusFrozenShield
import PaperAlignment.FormFrame
import PaperAlignment.FormShortSpatial

/-! Selection on physical frames using the same heat fraction in the
profile error, local squares, potential and marked limits. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shortFieldFramesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}

variable [ζ₀ : PrefixWidth]

def ThermalRealization (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B H : ℝ) (f : ℕ → Frame Ω m)
    (p : ℝ) (E : ℕ → Set (Space Ω)) (zero : Bool) : Prop :=
  ∃ (ρ : ℕ → ℕ) (v : ℕ → Visit (supply P) (CourseRange W φ m L B)),
    StrictMono ρ ∧ (∀ n, (v n).p = (f (ρ n)).a ∧ (v n).j = (f (ρ n)).j ∧
      (v n).site.z = (f (ρ n)).center) ∧
    ∃ b : ThermalChoice W φ v H p (E ∘ ρ), (zero = true → b.profile = 0) ∧ Nonempty (b.Spatial)

def ThermalFrames (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B H : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∀ (J : ℝ) (f : ℕ → Frame Ω m), Tendsto (fun n => (f n).a.i.length) atTop atTop →
    (∀ᶠ n in atTop, (f n).admitted W φ L B J rates) →
    Tendsto (fun n => (f n).a.i.ε/(f n).radius) atTop (𝓝 0) →
    ∀ p : ℝ, 0 ≤ p → p < H → ∀ E, AtPrice P f p E →
      ThermalRealization W φ L B H f p E false ∧
      ∀ (A : ℕ → Set (Space Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, (f n).localEvent W φ (A n) (κ n) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*(f n).a.i.length)*(supply P).real (A n) ≤ (supply P).real (E n)) →
        ThermalRealization W φ L B H f p E true

theorem PaperPrefixAt.thermal_frames (hp : PaperPrefixAt W φ m L B T rates)
    (hs : ShortSpatialAt W φ m L B H rates) : ThermalFrames W φ m L B H rates := by
  intro J f hl ha ht p h₀ hH E hE
  obtain ⟨_,_,h⟩ := hp (show (0:ℝ) < 1/16 by norm_num) le_rfl J 1 le_rfl
  have hw : ∀ᶠ n in atTop, (f n).admitted W φ L B J rates ∧
      priorSafe (f n).a P ((f n).j+1) := by
    filter_upwards [ha,hl.eventually h] with n hn hm
    exact ⟨hn,((hm (f n).a rfl hn.1 ((f n).j+1) (f n).inside).1 hn.2).1⟩
  obtain ⟨ρ,hr,hu⟩ := extraction_of_frequently_atTop hw.frequently
  let v (n : ℕ) := (f (ρ n)).visit (hu n).1.1.origin (hu n).2
  have hprice : AtCost v p (E ∘ ρ) := by
    obtain ⟨e,he,hb⟩ := hE
    intro a ha'
    suffices hx : ∀ᶠ n in atTop, Real.exp (-a*(f n).a.i.length) ≤ (supply P).real (E n) from
      hr.tendsto_atTop.eventually hx
    filter_upwards [hb,he.eventually (gt_mem_nhds (sub_pos.mpr ha'))] with n hn he'
    refine le_trans (Real.exp_le_exp.mpr ?_) hn
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [he']) (f n).a.i.length_pos.le)
  obtain ⟨⟨b,hb⟩,hc⟩ := hs J v (hl.comp hr.tendsto_atTop) (.of_forall fun n => (hu n).1)
    (ht.comp hr.tendsto_atTop) p h₀ hH (E ∘ ρ) hprice
  refine ⟨⟨ρ,v,hr,fun _ => ⟨rfl,rfl,rfl⟩,b,by simp,hb⟩,?_⟩
  intro A κ γ hk hg hx
  have hk' : Tendsto (fun n => 2 * κ (ρ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hk.comp hr.tendsto_atTop).const_mul 2
  obtain ⟨c,hc₀,hh⟩ := hc (A ∘ ρ) _ (γ ∘ ρ) hk' (hg.comp hr.tendsto_atTop) (by
    filter_upwards [hr.tendsto_atTop.eventually hx] with n hn
    have hs' : Shrink W φ (v n) (A (ρ n)) (κ (ρ n)) := hn.1
    have hκ : 0 < κ (ρ n) := (hs'.independent 0).choose_spec.1
    exact ⟨Shrink.shield (by positivity) (by rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact hs'),hn.2⟩)
  exact ⟨ρ,v,hr,fun _ => ⟨rfl,rfl,rfl⟩,c,fun _ => hc₀,hh⟩


end Critical.Shield.Alarm.Selection
