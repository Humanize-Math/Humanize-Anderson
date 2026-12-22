import PaperAlignment.CommonSafeTrial
import Critical.TransitArcScalarReadingAdvance
import Critical.TangentDuoCrudeBoth
import Critical.AnnulusFreeRareLimit
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPanelGridsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)

open Room LinearFlow
open Tangent.Match

open Cubic.Feed (endPrice traceBudget)


open FreeSum
open Cubic.Feed (duoScale)

def SafeTrialTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R : ℝ)
    (hβ : β ≤ 1/100000000) : Prop :=
  ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop,
    ∀ {A u₀ r v σ C₀ f d₀ : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      SafeTrialSite s b r v N σ J R C₀ u₀ L →
      CeilingTests s b L r v σ N θ M D₀ J R f d₀ hβ

theorem SensorSetup.safe_trial_ceiling {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ D₀ in atTop,
    ∀ᶠ N in atTop, RareVolume N → ∀ {A u₀ r v σ C₀ f d₀ K₀ H : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      SafeTrialSite s b r v N σ J R C₀ u₀ L →
      CeilingTests s b L r v σ N θ M D₀ J R f d₀ hβ →
      PairedReturn s b L r v σ N θ M D₀ J R C₀ f d₀ K₀ H hβ := by
  have ht := h.paired_at_price hcover hsc hB family hnorm hT hh hδ hβ hg
  filter_upwards [ht] with R ht
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with J ht hJ
  intro θ hθ hu
  filter_upwards [ht θ hθ hu] with M ht
  filter_upwards [ht] with D₀ ht
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with N ht hN
  intro hvol A u₀ r v σ C₀ f d₀ K₀ H s b L site htest
  intro d p hd hp hfil hmend hsig hline hD hpath e r₀ X Y S a ha hearly hlate _hprob hL hm hl _hrow
  obtain ⟨hb,hspin⟩ := htest d p hd hp hfil hmend hsig hline hD hpath
  have ha' := site.positive.trans_le ha
  have hs : a • ((σ/a) • L) = σ • L := by
    rw [smul_smul,mul_div_cancel₀ _ ha'.ne']
  have hred := ceiling_direction hN d.fit.low hJ ha' hm hL hl
  rw [hs] at hred
  obtain ⟨ξ,Q,hξ,hξa,hmo,hQ,hv,he,hclip,hcase⟩ := hred
  have hcost : (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*ξ) ∧
      (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*ξ) := by
    rcases hcase with hsame|⟨hc,hne,_⟩
    · rw [hsame]
      exact ⟨hearly,hlate⟩
    rw [hc]
    exact hb hne
  have hst := ht hvol d p hd hp hfil hmend hpath site.interior site.safe site.free
    (v:=v) (L:=Q) hξ hQ hmo hv
  rw [he] at hst
  exact (hst hclip hcost.1 hcost.2 (hspin ξ Q hξ he hQ hmo hv hclip hcost)).dilate hξa

theorem SensorSetup.safe_trial_reading {u : ℝ} (h : SensorSetup W φ m B K u)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∀ᶠ M in atTop, ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop,
        ∀ {A u₀ r v σ C₀ f d₀ : ℝ} {s : Gauge W φ m B A}
          {b : ℝ → State} {L : Coordinates.Kinetic},
          SafeTrialSite s b r v N σ J R C₀ u₀ L →
          ReadingCeiling s b L r v σ N θ M D₀ J R f d₀ hβ := by
  filter_upwards [h.crude_both hsc hB family hnorm hT hh hδ hβ hg] with R ht
  filter_upwards [ht,eventually_ge_atTop (0:ℝ)] with J ht hJ
  intro θ hθ _
  filter_upwards with M
  filter_upwards with D₀
  filter_upwards [ht hθ M D₀,eventually_ge_atTop (64:ℝ)] with N ht hN
  intro A u₀ r v σ C₀ f d₀ s b L site d p _ _ _ _ _ _ _ hpath e r₀ X Y S _
  have hg' := (hpath.scalar site.interior site.safe site.free d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans (coupling_band d.fit site.safe).2
  have hrun : Through (s.sample (b r)) P (-β*A) (2*R) := by
    intro k hk t ht₀ _
    linarith only [site.interior.bound k hk t ht₀,abs_nonneg (heightAt (s.sample (b r)) P k t)]
  have hw : (b r).2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg (b r).2.1)]
  have hga : 1 ≤ (b r).2.1*A := by
    have hc := (coupling_band d.fit site.safe).1
    have hc' := mul_le_mul_of_nonneg_left (show (b r).2.1^2 ≤ (b r).2.1 by nlinarith only [mul_le_mul_of_nonneg_left hw hg'.le])
      (show 0 ≤ N by linarith only [hN])
    linarith only [hc,hc',mul_le_mul_of_nonneg_left d.fit.low hg'.le]
  have hP := plate_grow hJ site.safe
  have hs : 1 ≤ S := Real.one_le_rpow (by linarith only [hN]) (by norm_num)
  have hc : 0 ≤ readingLimit A*‖e‖ :=
    mul_nonneg ((Real.exp_pos A).le.trans (readingLimit_ge A)) (norm_nonneg _)
  have hx : ‖(b r).2.1‖ ≤ 1 := by rw [Real.norm_of_nonneg hg'.le]; exact hw
  obtain ⟨hl,hr⟩ := ht d p hP hg' hx hga hq hrun e
  have ha := le_mul_of_one_le_left hc hs
  exact ⟨fun i hi => (hl i hi).trans ha, fun i hi => (hr i hi).trans ha⟩

theorem SensorSetup.safe_trial_inputs {u : ℝ} (g : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hpat : Room.TerminalPatterns W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ M,
    InteriorChecks W φ m B N J R θ M D₀ →
    ∀ {A u₀ r v σ C₀ f d₀ : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      SafeTrialSite s b r v N σ J R C₀ u₀ L →
      ReadingCeiling s b L r v σ N θ M D₀ J R f d₀ hβ →
      SheetInputs s b L r v σ N θ M D₀ J R f d₀ hβ := by
  filter_upwards [g.sheet_complete hcover hsc hB family hT hh hδ hβ hgauge hd hpat] with R ht
  filter_upwards [ht,eventually_ge_atTop (0:ℝ)] with J ht hJ
  intro θ hθ hu
  filter_upwards [ht θ hθ (by linarith only [hu])] with D₀ ht
  filter_upwards [ht,eventually_ge_atTop (64:ℝ)] with N ht hN
  intro M hc A u₀ r v σ C₀ f d₀ s b L site hceil
  intro d p hd' hp hfil hmend hsig hline hD hpath e r₀ X Y S bound
  refine ⟨hceil d p hd' hp hfil hmend hsig hline hD hpath,?_⟩
  intro ξ Q hξ he hQ hm hl _hscaled hbound hpos hf i hi
  have hg' := (hpath.scalar site.interior site.safe site.free d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans (coupling_band d.fit site.safe).2
  have hrun : Through (s.sample (b r)) P (-β*A) (2*R) := by
    intro k hk t ht₀ _
    linarith only [site.interior.bound k hk t ht₀,abs_nonneg (heightAt (s.sample (b r)) P k t)]
  have hw : (b r).2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg (b r).2.1)]
  have hga : 1 ≤ (b r).2.1*A := by
    have hc := (coupling_band d.fit site.safe).1
    have hc' := mul_le_mul_of_nonneg_left (show (b r).2.1^2 ≤ (b r).2.1 by nlinarith only [mul_le_mul_of_nonneg_left hw hg'.le])
      (show 0 ≤ N by linarith only [hN])
    linarith only [hc,hc',mul_le_mul_of_nonneg_left d.fit.low hg'.le]
  have hP := plate_grow hJ site.safe
  refine ht d p ((le_abs_self _).trans hD) hP hga hq hrun hi (hf i hi) hpos ?_
  intro hne
  have he' : e ≠ 0 := by
    intro hz
    apply hne
    unfold Y
    rw [Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg',hz]
    rfl
  have hc' := hc d p hmend hD hsig hline hP hg' hq hrun (v:=v) (L:=Q) hξ hm hQ hl
  rw [he] at hc'
  exact hc' he' hbound.2 hf i hi

theorem SensorSetup.safe_trial_sheet {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hv : ∀ᶠ N in atTop, RareVolume N) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ {A u₀ r v σ C₀ f d₀ M : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      SafeTrialSite s b r v N σ J R C₀ u₀ L →
      SheetInputs s b L r v σ N θ M D₀ J R f d₀ hβ →
      CeilingTests s b L r v σ N θ M D₀ J R f d₀ hβ := by
  obtain ⟨T,hT'⟩ := eventually_atTop.1 hv
  filter_upwards [h.spin_frames hcover hsc hB family hnorm hT hh hδ hβ] with R ht
  filter_upwards [ht,eventually_ge_atTop (0:ℝ)] with J ht hJ
  intro θ hθ hu
  filter_upwards [ht θ hθ hu] with D₀ ht
  filter_upwards [ht,eventually_ge_atTop T,eventually_ge_atTop (64:ℝ)] with N ht hn hN
  intro A u₀ r v σ C₀ f d₀ M s b L site htest
  intro d p hd hp hfil hmend hsig hline hD hpath e r₀ X Y S bound
  obtain ⟨hb,hspin⟩ := htest d p hd hp hfil hmend hsig hline hD hpath
  refine ⟨hb,?_⟩
  intro ξ Q hξ he hQ hm hl hscaled hbound i hi
  have hg' := (hpath.scalar site.interior site.safe site.free d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans (coupling_band d.fit site.safe).2
  have hrun : Through (s.sample (b r)) P (-β*A) (2*R) := by
    intro k hk t ht₀ _
    linarith only [site.interior.bound k hk t ht₀,abs_nonneg (heightAt (s.sample (b r)) P k t)]
  have hw : (b r).2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg (b r).2.1)]
  have hga : 1 ≤ (b r).2.1*A := by
    have hc := (coupling_band d.fit site.safe).1
    have hc' := mul_le_mul_of_nonneg_left (show (b r).2.1^2 ≤ (b r).2.1 by nlinarith only [mul_le_mul_of_nonneg_left hw hg'.le])
      (show 0 ≤ N by linarith only [hN])
    linarith only [hc,hc',mul_le_mul_of_nonneg_left d.fit.low hg'.le]
  have hga' : 1 ≤ (b r).2.1*(2*A) := by linarith only [hga]
  have hratio : forward (Tangent.Radii.radius A A θ 0) (b r).2.1 Y = 0 ∨
      ξ ≤ readingLimit A * ‖forward (Tangent.Radii.radius A A θ 0) (b r).2.1 Y‖ := by
    unfold Y
    rw [Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg']
    rcases hscaled with hzero|hbound
    · left
      change e = 0 at hzero
      rw [hzero]
      rfl
    right
    exact hbound.trans (mul_le_mul_of_nonneg_left
      ((norm_fst_le (e,(0:State))).trans (norm_snd_le ((0:ℝ),e,(0:State)))) (readingLimit_pos _).le)
  have hf := ht d p hmend (plate_grow hJ site.safe) hg' hq hrun (v:=v) (L:=Q) hξ hm hQ hl
  rw [he] at hf
  have hframe : ∀ k, ∀ hk : k < p.grid.part.count,
      p.SheetFrame hk Y (b r).2.1 (duoScale N ξ) :=
    fun k hk => hf hratio k hk (hbound.2 k hk.le)
  have hpos : 0 < duoScale N ξ := by
    have hnp := zero_lt_one.trans d.fit.positive
    unfold duoScale Tangent.Origin.root
    positivity
  exact (hframe i hi).realize (hT' A (hn.trans d.fit.low)) hga'
    (hspin ξ Q hξ he hQ hm hl hscaled hbound hpos hframe i hi)

theorem SensorSetup.safe_trial_tests {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (_hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, SafeTrialTests W φ m B R hβ := by
  obtain ⟨hgrad,hpat⟩ := h.terminal_samples16 hB family hT hh hδ hβ
  have hd : DecisionJets W φ m B := sensor_jets W φ m B
  filter_upwards [h.safe_trial_sheet hcover hsc hB family hnorm hT hh hδ hβ rare_volume,
    h.safe_trial_reading hsc hB family hnorm hT hh hδ hβ hg,
    h.safe_trial_inputs hcover hsc hB family hT hh hδ hβ hg hd hpat,
    h.spin_actual_axis hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad,
    h.spin_localized hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad] with R hf hc ht ha hl
  unfold SafeTrialTests
  filter_upwards [hf,hc,ht,ha,hl] with J hf hc ht ha hl
  intro θ hθ hu
  filter_upwards [hc θ hθ hu] with M hc
  filter_upwards [hf θ hθ hu,hc,ht θ hθ hu,ha θ hθ hu,hl θ hθ hu] with D₀ hf hc ht ha hl
  filter_upwards [hf,hc,ht,ha,hl] with N hf hc ht ha hl
  have hi : InteriorChecks W φ m B N J R θ M D₀ := by
    intro A σ x s d p _hm hd hs hline hP hg hq hrun b r v L hσ hm hL hv e X he hbound _hf i h
    have hu' (k : ℕ) (hk : k < i) : p.terminalRows.D k X ≤ N^(1/50:ℝ)*σ :=
      hbound k (hk.trans h).le
    exact ⟨ha d p hd hs hline hP hg hq hrun (v:=v) (L:=L) hσ hm hL hv i h hu' he,
      hl d p hd hs hline hP hg hq hrun (v:=v) (L:=L) hσ hm hL hv i h hu' he⟩
  intro A u₀ r v σ C₀ f d₀ s b L site
  exact hf site (ht M hi site (hc site))


#print axioms SensorSetup.safe_trial_tests
end Board
end Gauge
end Critical.Shield.Method.Vary
