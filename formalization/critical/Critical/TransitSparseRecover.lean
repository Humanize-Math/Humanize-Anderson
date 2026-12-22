import Critical.TransitSparseEnvelope
import Critical.TransitSparseGood
import Critical.TransitSparseTemplate
import Critical.MeterFault

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseRecoverInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room Spatial

private theorem coincide (d : Modes.Sample (Space Ω)) {u t : Space Ω}
    (he : d.A u = d.A t) : d.V u = d.V t := by
  have ha : (UnitTorusDomain : Set UnitTorusL2) ⊆ {v | d.V u v = d.V t v} := by
    intro v hv
    have hh := DFunLike.congr_fun he (⟨v,hv⟩ : UnitTorusDomain)
    rw [d.apply,d.apply] at hh
    exact add_left_cancel hh
  exact ContinuousLinearMap.ext fun v =>
    closure_minimal ha (isClosed_eq (d.V u).continuous (d.V t).continuous)
      (torusFreeDomain_dense (L := 1) v)

variable [StandardBorelSpace Ω]

theorem replay (E : Set (Space Ω)) (hE : MeasurableSet E) (j : ℕ) :
    ∃ B, MeasurableSet B ∧ (ν₀).real B ≤ (supply P).real E ∧
      ∀ z ∉ B, ∃ t ∉ E, (h.stage j).A (restore W z) = (h.stage j).A t ∧
        (h.stage j).V (restore W z) = (h.stage j).V t := by
  letI : BorelSpace FieldSample := ⟨rfl⟩
  letI : PolishSpace FieldSample := inferInstance
  letI : BorelSpace (Tape j) := inferInstance
  letI : PolishSpace (Tape j) := inferInstance
  have he : (supply P).map (h.deck j) = (ν₀).map (h.deck j ∘ restore W) :=
    (m.restore_law W φ h.data.i s.grid j).symm
  obtain ⟨B,hB,hb,hr⟩ := match_event (h.deck_measurable j)
    ((h.deck_measurable j).comp (restore_measurable W)) he hE
  refine ⟨B,hB,hb,?_⟩
  intro z hz
  obtain ⟨t,ht,he'⟩ := hr z hz
  have ha : (h.stage j).A (restore W z) = (h.stage j).A t := by
    rw [← h.play_eq,← h.play_eq,he']
    rfl
  exact ⟨t,ht,ha,coincide _ ha⟩

def ActualPulse (c : ℝ) :=
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*A) ∧
    ∀ z l, l < j₀ → Real.exp (-A/30) ≤ s.grid.t (l+1) →
      ∀ x b : UnitTorus, ∀ᵐ u ∂(volume : Measure UnitTorus), dist u b ≤ Real.exp y →
        ‖blur s l ((a₀).G z (heatAtom y x)) u‖ ≤
        Real.exp (-c*(dist b x/Real.exp y))*pulseBill β A E z

variable {c : ℝ}

theorem recovered (hy : y ≤ 0)
    (he : PulseEnvelope (s.fixedCourse h.pos w.2.1) P (j₀) y A c (ℕ → Ω)) :
    ActualPulse p h c := by
  obtain ⟨E,hE,hp,hh⟩ := he
  obtain ⟨B,hB,hb,hr⟩ := replay h E hE (j₀)
  -- A second representative works even on the exceptional part of the new event.
  refine ⟨B,hB,hb.trans hp,?_⟩
  intro z l hl ht x b
  have hn := s.rolling_good.2.1.1
  have h₀ : (1:ℝ) ≤ (⌊A⌋₊:ℝ) := by exact_mod_cast Nat.one_le_of_lt (by exact_mod_cast hn : 0 < ⌊A⌋₊)
  have he : (a₀).S = (Real.exp y)^2 := by
    change RealAxis.HeatSymbol.time (-y) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hi : s.grid.t (l+1) ≤ Real.exp y^2 :=
    (s.grid.increasing (show l+1 ≤ s.grid.firstFace y from hl) p.bound).trans
      ((s.grid.onArc p.bound p.arc).before.trans_eq he)
  have hL : s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hn)).mpr
      (hi.trans ((pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hy)).trans
        (one_le_pow₀ h₀)))
  have hu : s.startTime ≤ s.grid.t (l+1) :=
    s.grid.first _ (hl.trans_le p.bound)
  have hs : (⌊A⌋₊:ℝ) ≤ A := Nat.floor_le (s.pos.le)
  have hc : ∃ t, (h.stage (j₀)).A (restore W z) = (h.stage (j₀)).A t ∧
      (h.stage (j₀)).V (restore W z) = (h.stage (j₀)).V t ∧
      pulseBill β A E t ≤ pulseBill β A B z := by
    by_cases hz : z ∈ B
    · refine ⟨restore W z,rfl,rfl,?_⟩
      rw [pulseBill,pulseBill,Set.indicator_of_mem hz]
      by_cases hs : restore W z ∈ E <;> simp [hs,(Real.exp_pos _).le]
    obtain ⟨t,ht,h₁,h₂⟩ := hr z hz
    exact ⟨t,h₁,h₂,by simp [pulseBill,hz,ht]⟩
  obtain ⟨t,ha,hv,hc⟩ := hc
  filter_upwards [hh (a₀) z t ha hv rfl he (s.grid.pos _) hn hL hs hu ht hi x b] with u hu
  exact fun H => (hu H).trans (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
