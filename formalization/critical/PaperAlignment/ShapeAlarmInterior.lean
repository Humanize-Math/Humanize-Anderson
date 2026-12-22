import PaperAlignment.ShapeAlarmCrossing
import PaperAlignment.ShapeExitFinal
import Critical.StripAlong

/-! No encounter at a single fixed price suffices on the actual gauge.
The initial mass factor J is fixed before the radius R. The macroscopic
length is taken large only after the prices have been chosen. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmInterior : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open OffBall.Source.Scan
variable {a : Course (Space Ω) m} {i j : ℕ} {R A u x y : ℝ}

variable {rates : Contact.Rates} {L κ : ℝ}
open TwoLoop.Return.FinitePart (segment)
variable {e : TailRange}
open Vary
open Vary.Gauge.Room (segmentD)
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem segment_interior (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (J : ℝ)
    (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ R in atTop, ∃ K : ℝ, 1 ≤ K ∧
      ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1),
      ∀ (s : Gauge W (segment φ ψ t₀ ht₀) m B N) (x : State), Trajectory.Body.Safe β J N x →
        ¬m.Encounter W (segment φ ψ t₀ ht₀) q B K (record s.pos x) →
        ∃ u, Interior (s.sample x) P R u := by
  obtain ⟨l,hc,hi⟩ := ((segment_peel_control W φ ψ m 2 (by norm_num) d hb hT).and
    (segment_all_inward W φ ψ m 2 (by norm_num) d hh hb hδ hu hT)).exists
  let rates := rateAt l
  let U := 2*(4+2*rates.L*Stay.greenCost rates.c)
  let V := J+((segmentD φ ψ)^2+J)/β
  filter_upwards [hi,eventually_ge_atTop (0:ℝ),eventually_ge_atTop U,eventually_gt_atTop V]
    with R hir hR hU hV
  have hA : U ≤ 5*R := by linarith only [hR,hU]
  have hD : V < 5*R := by linarith only [hR,hV]
  obtain ⟨e,he⟩ := hc J (6*R)
  obtain ⟨e',he'⟩ := he.prefix
  obtain ⟨K,hK,hm⟩ := m.segment_moments W φ ψ q (L := 2) (B := B) d rates e' hA
  refine ⟨rates.K,rates.one_le_K,?_⟩
  filter_upwards [hir J (6*R) le_rfl,he' K hK,hm,Real.tendsto_exp_atTop.eventually
    (eventually_gt_atTop (2*(max φ.radius ψ.radius+3)))] with N hin hpre hma ht
  intro t₀ ht₀ s x hx hne
  let χ := segment φ ψ t₀ ht₀
  let p := record s.pos x
  let r := s.mesh x
  let h := s.start x
  let y := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  have hp := principal s.pos x hx s.large
  have hf := s.fits_at x
  have hy : |y| ≤ 2*β/1000 := by
    unfold y p
    rw [clock_eq s.pos x hx.toInside,(values s.pos x hx.toInside).2.2,record_length]
    exact hx.clock
  have ha := s.valid hx
  have hv := hin ht₀ (s.sample x) (s.at_length x) ha
  have hu' := segment_initial ht₀ ha (by rw [s.at_length]; exact ht) hD
  apply hv.before_crossing (visible ha) hu'
  intro j hj t he hnear hprior hheight
  obtain ⟨hlo,hpt⟩ := hpre ht₀ (s.sample x) (s.at_length x) ha j hj t he hnear hprior
  have hz : |m.track W χ q p r h j t| ≤ 5*R*p.g^2+p.g^2 := by
    rw [m.track_supply W χ q p r h hf hp s.step y hj he]
    exact hheight
  obtain ⟨hmom⟩ := hma ht₀ p r h hf hp s.step j hj t he hz hlo hpt
  apply lt_of_not_ge
  intro hh₁
  apply hne
  have hs : 5*R*p.g^2 ≤ |m.track W χ q p r h j t| := by
    rw [m.track_supply W χ q p r h hf hp s.step y hj he]
    exact hh₁
  rw [m.track_value W χ q p r h hf hp s.step hj he] at hs
  refine ⟨r,r.onArc hj he,y,hy,fun _ _ _ _ => ?_⟩
  exact ⟨fun i hi => (hprior i hi).safe,
    m.stopped_interior W χ q p r h (r.onArc hj he) hf hp s.step (hmom.integrals hs)⟩

end Critical.Shield.Method.MeanPath
end
