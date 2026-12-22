import PaperAlignment.ShapeAlarmAverage
import PaperAlignment.ShapeAlarmTests
import PaperAlignment.ShapeMasksInduction
import PaperAlignment.ShapeMasksBoot

/-! No change in the fixed price or the prior tail is needed as the profile varies. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmTrusted : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier}
  {β N K B L J κ : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm Topology TwoLoop.Return.FinitePart Set
open PointCut.Look (OnSegment)
variable {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

open OffBall.Source

theorem SegmentPrefixControl.vary_priorTests (h : SegmentPrefixControl W φ ψ q m L B J κ rates e)
    {e' : TailRange} (hₚ : SegmentPeelControl W φ ψ q m L B J κ rates e')
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hK : 1 < (β/6)^(1/4:ℝ)*K) :
    VaryTests W φ ψ m (L+1) B scope (CappedRecord W q m L B J κ) K := by
  obtain ⟨a⟩ := exists_rareWeightedProbeFamily
  have hp := d.profiles
  have hmv := d.moving
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  have hu : min e.z 1 ≤ 1 := min_le_right _ _
  have hα : (0:ℝ) < 1/4 := by norm_num
  have h₁ : (1:ℝ)/8 ≤ 1/4 := by norm_num
  have h₂ : (1:ℝ)/4 ≤ 1 := by norm_num
  refine ⟨fun _ _ _ a => a.1.origin,⟨d⟩,?_,?_,?_⟩
  · intro v M hv _ _ _ χ hχ ha _ k hj
    exact ⟨AdmissibleRecord.shape_reference hv (fun n => (ha n).1),
      AdmissibleRecord.vary_direct hv (fun n => (ha n).1) hj⟩
  · intro v M hv hm _ _ χ hχ ha hi t
    obtain ⟨ρ,hr,u,hu',hlim⟩ := h.vary_average hₚ hb d hK hχ hv ha t
    let w := v ∘ ρ
    let t' := restrictTiming t hr
    have hw : Tendsto (length w) atTop atTop := hv.comp hr.tendsto_atTop
    have hmw : Tendsto (margin w) atTop (𝓝 M) := hm.comp hr.tendsto_atTop
    have h₀ (n) : CappedRecord W q m L B J κ ((χ ∘ ρ) n) (w n).p (w n).j := ha (ρ n)
    have h₃ (n) : (w n).site.microscopic := hi (ρ n)
    have h₄ := h.vanishing (hχ.sub ρ) hw h₀ hmv a hα h₁
    have h₅ := h.capped (hχ.sub ρ) hw h₀
    have h₆ := Boot.vary_size_record hw (fun n => (h₀ n).1)
    refine ⟨ρ,hr,AdmissibleRecord.shape_reference hw (fun n => (h₀ n).1),?_,
      Flux.early t' a hα le_rfl,?_⟩
    · exact Mark.vary_raw_marks hp hl hb (hχ.sub ρ) (fun n => (h₀ n).1.origin) hw hmv hz hu e.rate e.strength
        h₅ M hα h₁ h₂ (by positivity) h₆ h₃ t' hlim hu'.1 hu'.2
    exact Boot.vary_record_changes (hχ.sub ρ) hp hl hb (fun n => (h₀ n).1) hw hmv hz hu e.rate e.strength h₅
      hmw h₃ t' a hα h₁ le_rfl h₄
  · intro v M hv _ _ _ χ hχ ha hi t
    obtain ⟨ρ,hr,u,hu',hlim⟩ := h.vary_average hₚ hb d hK hχ hv ha t
    let w := v ∘ ρ
    let t' := restrictTiming t hr
    have hw : Tendsto (length w) atTop atTop := hv.comp hr.tendsto_atTop
    have h₀ (n) : CappedRecord W q m L B J κ ((χ ∘ ρ) n) (w n).p (w n).j := ha (ρ n)
    have h₃ (n) : ¬ (w n).site.microscopic := hi (ρ n)
    have h₄ := h.vanishing (hχ.sub ρ) hw h₀ hmv a hα h₁
    have h₅ := h.capped (hχ.sub ρ) hw h₀
    have ho (n) := (h₀ n).1.origin
    let step n := Classical.choice (Visit.after_start (v := w n) (ho n).regular (h₃ n))
    obtain ⟨r⟩ := AdmissibleRecord.shape_reference hw (fun n => (h₀ n).1)
    have hanchor := hₚ.retained_anchors hb d (hχ.sub ρ) hw h₀ step
    have hs (n : ℕ) : (w n).p.a.ω = matrixSymbol (r.G n) := by rw [r.symbol n]; rfl
    refine ⟨ρ,hr,⟨r⟩,?_,step,hanchor.mass (hχ.sub ρ) ho hw r.near hs r.clock,
      Flux.late t' a hα le_rfl hw,?_⟩
    · exact Mark.vary_cut_marks hp hl hb (hχ.sub ρ) ho hw hmv hz hu e.rate e.strength h₅ M hα h₁ h₂
        step t' hlim hu'.1 hu'.2
    exact Scan.vary_cut_changes (hχ.sub ρ) hp hl hb ho hw hmv hz hu e.rate e.strength h₅ M step t' a
      hα h₁ le_rfl h₄

theorem MeanPath.segment_trusted (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hh : 103 < m.H)
    (hk : 1 ≤ K) (hm : 1 < (β/6)^(1/4:ℝ)*K) (hk' : 8*(10*q.setup.δ)*K < 1/100)
    (hT : TalentiSharpSobolev4) (h : SegmentPeelControl W φ ψ q m L B J κ rates e) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1),
      ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ t₀ ht₀) q m L B J a → ∀ j ≤ a.r.k,
      withinCap a P (κ * a.i.variance) j → priorSafe a P j := by
  obtain ⟨e',h'⟩ := h.prefix
  have p := h'.vary_priorTests (scope := fun _ => True) h hl hb d hm
  obtain ⟨T,ht⟩ := p.uniform hT hh hk hk'
  filter_upwards [eventually_ge_atTop T] with N hn
  intro t₀ ht₀ a ha hr j hj hc
  refine ht ht₀ a trivial (hn.trans_eq ha.symm) j hj ?_
  intro i hi hp
  exact ⟨hr,hp,fun l hli => hc l (hli.trans_le hi)⟩

end Critical.Shield.Method
end
