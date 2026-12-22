import PaperAlignment.CommonSafeCeiling
import Critical.TransitArcScalarSheetInterior
import Critical.TransitArcScalarReadingAdvance
import Critical.TransitArcScalarAdaptiveWindows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeSheetInteriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (duoScale)
open FreeSum

theorem SensorSetup.safe_sheet_inputs {u : ℝ} (g : SensorSetup W φ m B K u)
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
    ∀ {A y r v σ C₀ f d₀ : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      s.SafeOrbitSite b r v y N σ J R C₀ L →
      ReadingCeiling s b L r v σ N θ M D₀ J R f d₀ hβ →
      SheetInputs s b L r v σ N θ M D₀ J R f d₀ hβ := by
  filter_upwards [g.sheet_complete hcover hsc hB family hT hh hδ hβ hgauge hd hpat] with R ht
  filter_upwards [ht,eventually_ge_atTop (0:ℝ)] with J ht hJ
  intro θ hθ hu
  filter_upwards [ht θ hθ (by linarith only [hu])] with D₀ ht
  filter_upwards [ht,eventually_ge_atTop (64:ℝ)] with N ht hN
  intro M hc A y r v σ C₀ f d₀ s b L site hceil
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

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeReadingAdvanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


/-- Both sample estimates follow at every rescaled direction after bounding
the uncut readings once at the common upper price. -/
theorem SensorSetup.safe_reading_advance {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    {ξ : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000)
    (hv : ∀ᶠ N in atTop, RareVolume N) :
    ∀ᶠ R in atTop,
    (∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∀ᶠ M in atTop, ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop,
        ∀ {A y r v σ C₀ f d₀ : ℝ} {s : Gauge W φ m B A}
          {b : ℝ → State} {L : Coordinates.Kinetic},
          s.SafeOrbitSite b r v y N σ J R C₀ L →
          ReadingCeiling s b L r v σ N θ M D₀ J R f d₀ hβ) →
    Batch.SafeAdaptiveWindows W φ m B R ξ := by
  obtain ⟨hgrad,hpat⟩ := h.terminal_samples16 hB family hT hh hδ hβ
  have hd : DecisionJets W φ m B := sensor_jets W φ m B
  filter_upwards [h.safe_sheet_advance hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hξ hu₀ hv,
    h.safe_sheet_inputs hcover hsc hB family hT hh hδ hβ hg hd hpat,
    h.spin_actual_axis hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad,
    h.spin_localized hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad] with R advance ht ha hl
  intro hc
  apply advance
  filter_upwards [ht,ha,hl,hc] with J ht ha hl hc
  intro C₀ _hC₀ η hη
  let θ := min η (1/5000000000)
  have hθ : 0 < θ := lt_min hη (by norm_num)
  have hu : θ ≤ 1/5000000000 := min_le_right _ _
  refine ⟨θ,hθ,min_le_left _ _,?_⟩
  filter_upwards [hc θ hθ hu] with M hc
  intro c hc' F _hF T _hT
  obtain ⟨D₀,hD,ht,ha,hl,hc⟩ := ((eventually_ge_atTop T).and
    ((ht θ hθ hu).and ((ha θ hθ hu).and ((hl θ hθ hu).and hc)))).exists
  refine ⟨c,F,D₀,hc',le_rfl,le_rfl,hD,?_⟩
  filter_upwards [ht,ha,hl,hc] with N ht ha hl hc
  have hi : InteriorChecks W φ m B N J R θ M D₀ := by
    intro A σ x s d p _hm hd hs hline hP hg hq hrun b r v L hσ hm hL hv e X he hbound _hf i h
    have hu' (k : ℕ) (hk : k < i) : p.terminalRows.D k X ≤ N^(1/50:ℝ)*σ :=
      hbound k (hk.trans h).le
    exact ⟨ha d p hd hs hline hP hg hq hrun (v:=v) (L:=L) hσ hm hL hv i h hu' he,
      hl d p hd hs hline hP hg hq hrun (v:=v) (L:=L) hσ hm hL hv i h hu' he⟩
  intro A y r v σ s b L site
  exact ht M hi site (hc site)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeAdaptiveWindowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


theorem SensorSetup.safe_reading_ceiling {u : ℝ} (h : SensorSetup W φ m B K u)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∀ᶠ M in atTop, ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop,
        ∀ {A y r v σ C₀ f d₀ : ℝ} {s : Gauge W φ m B A}
          {b : ℝ → State} {L : Coordinates.Kinetic},
          s.SafeOrbitSite b r v y N σ J R C₀ L →
          ReadingCeiling s b L r v σ N θ M D₀ J R f d₀ hβ := by
  filter_upwards [h.crude_both hsc hB family hnorm hT hh hδ hβ hg] with R ht
  filter_upwards [ht,eventually_ge_atTop (0:ℝ)] with J ht hJ
  intro θ hθ _
  filter_upwards with M
  filter_upwards with D₀
  filter_upwards [ht hθ M D₀,eventually_ge_atTop (64:ℝ)] with N ht hN
  intro A y r v σ C₀ f d₀ s b L site d p _ _ _ _ _ _ _ hpath e r₀ X Y S _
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

theorem SensorSetup.safe_adaptive_windows {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    {ξ : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000) :
    ∀ᶠ R in atTop, Batch.SafeAdaptiveWindows W φ m B R ξ := by
  filter_upwards [h.safe_reading_advance hcover hwidth hsc hB family hnorm hT hh hδ hβ hg
    hξ hu₀ FreeSum.rare_volume,
    h.safe_reading_ceiling hsc hB family hnorm hT hh hδ hβ hg] with R ha hc
  exact ha hc

end Board
end Gauge
end Critical.Shield.Method.Vary
end

#print axioms Critical.Shield.Method.Vary.Gauge.Board.SensorSetup.safe_adaptive_windows
