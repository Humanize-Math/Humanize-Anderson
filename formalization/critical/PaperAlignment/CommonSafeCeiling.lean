import PaperAlignment.CommonSafeFrost
import Critical.TransitArcScalarCeiling
import Critical.TransitArcScalarCeilingRuns
import Critical.TransitArcScalarSheet
import Critical.TransitArcScalarSheetRuns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeCeilingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- It suffices to check a single ceiling for the two sets of readings.
The terminal tests only use directions below that ceiling or the zero direction. -/
theorem SensorSetup.safe_paired_ceiling {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ D₀ in atTop,
    ∀ᶠ N in atTop, RareVolume N → ∀ {A y r v σ C₀ f d₀ K₀ H : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      s.SafeOrbitSite b r v y N σ J R C₀ L →
      CeilingTests s b L r v σ N θ M D₀ J R f d₀ hβ →
      PairedReturn s b L r v σ N θ M D₀ J R C₀ f d₀ K₀ H hβ := by
  have ht := h.paired_at_price hcover hsc hB family hnorm hT hh hδ hβ hg
  filter_upwards [ht] with R ht
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with J ht hJ
  intro θ hθ hu
  filter_upwards [ht θ hθ hu] with M ht
  filter_upwards [ht] with D₀ ht
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with N ht hN
  intro hvol A y r v σ C₀ f d₀ K₀ H s b L site htest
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

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeCeilingRunsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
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

/-- Only the terminal cutoff has to be chosen after the front grid is known.
The scalar budgets U and H do not enter either of the two remaining tests. -/
def SafeCeilingRuns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R : ℝ) (hβ : β ≤ 1/100000000) : Prop :=
  ∀ᶠ J in atTop, ∀ C₀ ≥ (0:ℝ), ∀ η > (0:ℝ),
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ η ∧ ∀ᶠ M in atTop,
    ∀ c > (0:ℝ), ∀ F ≥ (0:ℝ), ∀ T > (0:ℝ),
      ∃ f d₀ D₀ : ℝ, 0 < f ∧ f ≤ c ∧ F ≤ d₀ ∧ T ≤ D₀ ∧
        ∀ᶠ N in atTop, ∀ {A y r v σ : ℝ} {s : Gauge W φ m B A}
          {b : ℝ → State} {L : Coordinates.Kinetic},
          s.SafeOrbitSite b r v y N σ J R C₀ L →
          CeilingTests s b L r v σ N θ M D₀ J R f d₀ hβ

theorem SensorSetup.safe_ceiling_advance {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    {ξ : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000)
    (hv : ∀ᶠ N in atTop, RareVolume N) :
    ∀ᶠ R in atTop, SafeCeilingRuns W φ m B R hβ → Batch.SafeAdaptiveWindows W φ m B R ξ := by
  filter_upwards [h.safe_paired_advance hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hξ hu₀,
    h.safe_paired_ceiling hcover hsc hB family hnorm hT hh hδ hβ hg] with R advance ht
  intro hc
  apply advance
  filter_upwards [hc,ht] with J hc ht
  intro C₀ hC₀ U _hU η hη
  obtain ⟨θ,hθ,hmin,hm⟩ := hc C₀ hC₀ (min η (1/5000000000)) (by positivity)
  obtain ⟨hη',hu⟩ := le_min_iff.mp hmin
  refine ⟨θ,hθ,hη',?_⟩
  filter_upwards [hm,ht θ hθ hu] with M hm ht
  intro c hc F hF G _hG
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and ht)
  obtain ⟨f,d₀,D₀,hf,hfc,hd,hD,hN⟩ := hm c hc F hF T (hT T le_rfl).1
  obtain ⟨hD₀,hd'⟩ := hT D₀ hD
  refine ⟨f,d₀,G,D₀,hf,hfc,hd,le_rfl,hD₀,?_⟩
  filter_upwards [hN,hd',hv] with N hN hd' hvol
  intro A y r v σ s b L site
  exact hd' hvol site (hN site)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeSheetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SensorSetup.safe_sheet_ceiling {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hv : ∀ᶠ N in atTop, RareVolume N) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ {A y r v σ C₀ f d₀ M : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic},
      s.SafeOrbitSite b r v y N σ J R C₀ L →
      SheetInputs s b L r v σ N θ M D₀ J R f d₀ hβ →
      CeilingTests s b L r v σ N θ M D₀ J R f d₀ hβ := by
  obtain ⟨T,hT'⟩ := eventually_atTop.1 hv
  filter_upwards [h.spin_frames hcover hsc hB family hnorm hT hh hδ hβ] with R ht
  filter_upwards [ht,eventually_ge_atTop (0:ℝ)] with J ht hJ
  intro θ hθ hu
  filter_upwards [ht θ hθ hu] with D₀ ht
  filter_upwards [ht,eventually_ge_atTop T,eventually_ge_atTop (64:ℝ)] with N ht hn hN
  intro A y r v σ C₀ f d₀ M s b L site htest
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

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeSheetRunsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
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


def SafeSheetRuns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R : ℝ) (hβ : β ≤ 1/100000000) : Prop :=
  ∀ᶠ J in atTop, ∀ C₀ ≥ (0:ℝ), ∀ η > (0:ℝ),
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ η ∧ ∀ᶠ M in atTop,
    ∀ c > (0:ℝ), ∀ F ≥ (0:ℝ), ∀ T > (0:ℝ),
      ∃ f d₀ D₀ : ℝ, 0 < f ∧ f ≤ c ∧ F ≤ d₀ ∧ T ≤ D₀ ∧
        ∀ᶠ N in atTop, ∀ {A y r v σ : ℝ} {s : Gauge W φ m B A}
          {b : ℝ → State} {L : Coordinates.Kinetic},
          s.SafeOrbitSite b r v y N σ J R C₀ L →
          SheetInputs s b L r v σ N θ M D₀ J R f d₀ hβ

theorem SensorSetup.safe_sheet_advance {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    {ξ : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000)
    (hv : ∀ᶠ N in atTop, RareVolume N) :
    ∀ᶠ R in atTop, SafeSheetRuns W φ m B R hβ → Batch.SafeAdaptiveWindows W φ m B R ξ := by
  filter_upwards [h.safe_ceiling_advance hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hξ hu₀ hv,
    h.safe_sheet_ceiling hcover hsc hB family hnorm hT hh hδ hβ hv] with R advance ht
  intro hc
  apply advance
  filter_upwards [hc,ht] with J hc ht
  intro C₀ hC₀ η hη
  obtain ⟨θ,hθ,hmin,hm⟩ := hc C₀ hC₀ (min η (1/5000000000)) (by positivity)
  obtain ⟨hη',hu⟩ := le_min_iff.mp hmin
  refine ⟨θ,hθ,hη',?_⟩
  filter_upwards [hm] with M hm
  intro c hc F hF T hT
  obtain ⟨G,hG⟩ := eventually_atTop.1 (ht θ hθ hu)
  obtain ⟨f,d₀,D₀,hf,hfc,hd,hD,hN⟩ := hm c hc F hF (max T G) (lt_max_of_lt_left hT)
  have ⟨hDT,hDG⟩ := max_le_iff.mp hD
  refine ⟨f,d₀,D₀,hf,hfc,hd,hDT,?_⟩
  filter_upwards [hN,hG D₀ hDG] with N hN hG
  intro A y r v σ s b L site
  exact hG site (hN site)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
