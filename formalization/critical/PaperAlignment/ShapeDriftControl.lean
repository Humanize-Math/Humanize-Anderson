import PaperAlignment.ShapeDriftLocked
import PaperAlignment.ShapeRadialInward
import Critical.AnnulusFrozenControl
import Critical.SpatialTotalPrefix
import Critical.TransitFlatIdentity
import Critical.MeterSensorSignals

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDControl : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 96000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {κ H Q y R : ℝ} {k : ℕ}
open TwoLoop.Return.FinitePart (segment)
open Alarm.OffBall.Source
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem Room.lockedTests_of_same (h : s.Room w) (hw : -w.1 = A)
    (hk : k ≤ s.grid.k) (ht : s.grid.logPoint k < -β*A) :
    k ≤ (s.sample w.2.1).r.k ∧ (s.sample w.2.1).r.logPoint k = s.grid.logPoint k ∧
    (LockedTests W φ (s.sample w.2.1) k κ H → LockedTests W φ (s.lockedSample w.2.1) k κ H) := by
  subst A
  obtain ⟨hl,he⟩ := Room.aligned_endpoint (s:=s) (w:=w) s le_rfl rfl hk ht
  exact ⟨hl,he,h.agreed_test s hk le_rfl rfl ht (fun j hj => h.stage_eq (hj.le.trans hk))⟩

theorem segment_locked_tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {H : ℝ} (hc : SegmentClipping W φ ψ H B) (hH : 0 ≤ H)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∃ κ > 0, ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
      ∀ {s : Gauge W (segment φ ψ tₛ htₛ) m B A} {w : Input}, s.Room w → -w.1 = A →
        Trajectory.Body.Safe β J A w.2.1 → Through (s.rolling A w.2.1) P (-A/100) (2*R) →
        ∀ {k}, k ≤ s.grid.k → s.grid.logPoint k ≤ -A/100 →
        LockedTests W (segment φ ψ tₛ htₛ) (s.lockedSample w.2.1) k κ H := by
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((segment_peel_control W φ ψ m 2 (by norm_num) hf hb hT).and
    (segment_all_inward W φ ψ m 2 (by norm_num) hf hh hb hδ hu hT)).exists
  filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).eventually hin] with R hr
  intro J
  obtain ⟨e,he⟩ := hpeel J (6*(2*R))
  obtain ⟨κ,hκ,hp⟩ := he.stopped_tests (by norm_num) hb hf hH hc hT hh hK hk' hm
  refine ⟨κ,hκ,?_⟩
  filter_upwards [hr J (6*(2*R)) le_rfl,hp] with A hi ht tₛ htₛ s w a hw hx hv k hk hy
  have ha := s.valid hx
  have he := s.at_length w.2.1
  have hβ : s.grid.logPoint k < -β*A := by
    linarith only [hy,s.pos,mul_le_mul_of_nonneg_right hu s.pos.le]
  obtain ⟨hl,hf,hg⟩ := a.lockedTests_of_same hw hk hβ
  rw [s.rolling_at_base] at hv
  exact hg (ht htₛ he ha (hi htₛ _ he ha) hv hl (hf.trans_le hy)).1

end Gauge
end Critical.Shield.Method.Vary
end
