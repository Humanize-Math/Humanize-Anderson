import Critical.ScoreOrdinary

/-! The intermediate cut is halfway back in the geometric mesh. Both
its radius relative to the observation radius and the finer radius
relative to it vanish, in exactly this order of iterated limits. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000
open ProbabilityTheory Method OffBall.Source Mass
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {α : ℝ}

  {T f z₁ c M : ℝ} {a : ∀ n, Scan.Base (v n)}


open Scan

theorem midway : Tendsto (fun p : ℕ × ℕ => (p.1/2,p.2)) rareIteratedLimit rareIteratedLimit := by
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop :=
    tendsto_atTop.2 fun k => (eventually_ge_atTop (2*k)).mono fun i hi => by omega
  refine tendsto_def.2 fun s hs => ?_
  rw [← Filter.eventually_mem_set,Filter.eventually_curry_iff] at hs ⊢
  exact ht.eventually hs

theorem middle_time (t : Timing v) :
    Tendsto (fun p : ℕ × ℕ => (v p.2).stamp (p.1/2+1)/(v p.2).time)
      rareIteratedLimit (𝓝 0) := by
  have hh := ((tendsto_nhdsWithin_iff.mp (Mark.relative_limit t)).1.comp midway).pow 2
  rw [zero_pow (show (2:ℕ) ≠ 0 by decide)] at hh
  refine hh.congr' (.of_forall fun p => ?_)
  exact Real.sq_sqrt (div_nonneg ((v p.2).stamp_pos _).le ((v p.2).p.r.pos _).le)

theorem delay_ratio (t : Timing v) :
    Tendsto (fun p : ℕ × ℕ => (v p.2).stamp (p.1+1)/(v p.2).stamp (p.1/2+1))
      rareIteratedLimit (𝓝 0) := by
  have hg := lt_add_of_pos_right (1:ℝ) q.setup.ratio
  refine tendsto_rareIteratedLimit_of_fixed_limits
    (b := fun j => t.τ (j+1)/t.τ (j/2+1)) (fun j => ?_) ?_
  · refine ((t.converge (j+1)).div (t.converge (j/2+1)) (t.τ_pos _).ne').congr'
      (.of_forall fun n => ?_)
    exact div_div_div_cancel_right₀ (show (v n).time ≠ 0 from ((v n).p.r.pos _).ne') _ _
  · have hh : Tendsto (fun n : ℕ => n-n/2) atTop atTop :=
      tendsto_atTop.2 fun k => (eventually_ge_atTop (2*k)).mono fun i hi => by omega
    refine ((tendsto_pow_atTop_atTop_of_one_lt hg).comp hh).inv_tendsto_atTop.congr'
      (.of_forall fun j => ?_)
    simp only [Pi.inv_apply,Function.comp_apply,Timing.τ]
    rw [pow_sub₀ _ (by linarith : 1+q.setup.g ≠ 0) (Nat.div_le_self j 2),← div_eq_mul_inv,inv_div]
    have hd := t.positive
    have hb : 0 < 1+q.setup.g := by linarith
    field_simp; ring

theorem quiet {X : ℕ × ℕ → ℝ} {Y : ℕ × ℕ → ℝ}
    (hy : Tendsto Y rareIteratedLimit (𝓝 0)) (h : ∀ j, ∃ E : ℕ → ℝ,
      Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop, |X (j,n)| ≤ Y (j,n)+E n) :
    Tendsto (fun p => |X p|) rareIteratedLimit (𝓝 0) := by
  choose E hE he using h
  have ht := hy.add (tendsto_rareIteratedLimit_of_fixed_limits
    (a := fun p => E p.1 p.2) hE tendsto_const_nhds)
  rw [add_zero] at ht
  exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
    (Filter.eventually_curry_iff.2 (.of_forall he)) ht

end Critical.Shield.Alarm.Selection

