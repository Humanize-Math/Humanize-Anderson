import Critical.ClockProfileRegular
import Critical.ContactSeedSurvey

/-! The covariance coefficient is bounded above and separated from zero
on every retained arc. This uses the accumulated clock error, including
the incoming jumps, before taking the endpoint of a partial interval. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

theorem PeelControl.profile_charges (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (step : ∀ n, (v n).Retained) :
    ∀ᶠ n in atTop, ∀ j ≤ (step n).k,
      ∀ x ∈ Icc ((step n).logRadius j) ((step n).logRadius (j+1)),
        (1/2)/length v n ≤ (step n).profile j x ∧
        (step n).profile j x ≤ |rates.L| *(2*Real.pi)^2/length v n := by
  obtain ⟨_,h'⟩ := h.prefix
  have he (n) := (ha n).1
  obtain ⟨r⟩ := AdmissibleRecord.reference hl he
  obtain ⟨G,δ,hG,hδ,hd⟩ := (h.retained_anchors hb d hl ha step).mass
    (fun n => (he n).origin) hl r.near (fun n => by rw [r.symbol]; rfl) r.clock
  have hc : Tendsto (fun n => Alarm.coefficient (G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have hh : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [Alarm.coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((hh.tendsto _).comp hG).const_mul (2*Real.pi^2))
  filter_upwards [hd,hc.eventually (lt_mem_nhds (by positivity : 0 < 2*Real.pi^2)),
    hδ.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),h'.survey hl ha 1 zero_lt_one]
    with n hn h₀ h₁ hs
  intro j hj x hx
  let i := (v n).p.i
  have hu := i.length_pos
  have hp := i.coupling_pos
  have hw : Record.Corridor i.length i := (he n).corridor
  change (1/2)/i.length ≤ _ ∧ _ ≤ _/i.length
  constructor
  · obtain ⟨_,u,he'⟩ := hn
    have hq : 1 ≤ i.strength^2 := by
      have h := hw.upper
      unfold Cutoff.y at h
      have hπ : 1 ≤ Real.pi^2 := by nlinarith only [Real.two_le_pi]
      apply le_of_mul_le_mul_left _ hu
      linarith only [mul_le_mul_of_nonneg_right hπ hu.le,
        (div_le_iff₀ (sq_pos_of_pos hp)).mp h]
    have hm : u.run.total ≤ (1/2)/i.length := by
      rw [le_div_iff₀ hu,mul_comm]
      exact he'.trans (le_of_lt h₁)
    have hh : j < u.run.n := Nat.lt_succ_of_le hj
    have ht : u.run.start j - u.run.B j x ≤ u.run.error j :=
      (u.run.smooth j hh).lower h₀ hx
    have hspent := u.run.spent_le (j+1) hh
    rw [u.run.spent_step] at hspent
    have hlow : i.strength^2/i.length - u.run.spent j ≤ u.run.start j :=
      u.run.lower h₀ j hh.le
    change (1/2)/i.length ≤ u.run.B j x
    have hshift : (1/2)/i.length + (1/2)/i.length ≤ i.strength^2/i.length := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hq]) hu.le
    linarith only [hshift,hlow,ht,hspent,hm,show 0 ≤ u.run.jump j from abs_nonneg _]
  · have hq := (hs j (hj.trans (step n).prior) x
      (scan_arc (hj.trans (step n).prior) (retained_arc (step n) hj hx))).1.pair
    rw [retained_field (he n).origin (step n) hj hx] at hq
    have hf := (step n).inputs (he n).origin hj hx
    have hm := norm_integral_le_integral_norm
      (μ := volume) (PairHeat.pair μ₀ ((step n).field j x) x)
    rw [PairHeat.pair_mass μ₀ hf,Complex.norm_real,Real.norm_eq_abs] at hm
    have h' : (step n).profile j x ≤ rates.L*(coupling i.strength i.ε)^2/2 :=
      (le_abs_self _).trans (hm.trans hq)
    have h₂ : (coupling i.strength i.ε)^2 ≤ (2*Real.pi)^2/i.length := by
      change (i.strength/Real.sqrt i.length)^2 ≤ _
      rw [div_pow,Real.sq_sqrt hu.le]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le hw.strength 2) hu.le
    rw [mul_div_assoc]
    refine h'.trans ?_
    have h₃ := mul_le_mul (le_abs_self rates.L) h₂ (sq_nonneg _) (abs_nonneg _)
    linarith only [h₃,show 0 ≤ |rates.L| *((2*Real.pi)^2/i.length) by positivity]

theorem PeelControl.profile_uniform (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        (1/2)/b.p.i.length ≤ r.profile j x ∧
        r.profile j x ≤ |rates.L| *(2*Real.pi)^2/b.p.i.length := by
  by_contra hf
  rw [eventually_atTop] at hf
  have bad (n : ℕ) : ∃ b : Visit (law P : Measure (Space Ω)) scope,
      (n:ℝ) ≤ b.p.i.length ∧ ObservedRecord W φ q m L B J rates b.p b.j ∧
      ∃ r : b.Retained, ¬ (∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        (1/2)/b.p.i.length ≤ r.profile j x ∧
        r.profile j x ≤ |rates.L| *(2*Real.pi)^2/b.p.i.length) := by
    by_contra h'
    apply hf
    refine ⟨n,fun _ hn b he h₀ r => ?_⟩
    exact not_not.mp fun h'' => h' ⟨b,hn.trans he,h₀,r,h''⟩
  choose v hn ha step hs using bad
  have hl : Tendsto (length v) atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  obtain ⟨n,he⟩ := (h.profile_charges hb d hl ha step).exists
  exact hs n he

end Critical.Shield.Method
