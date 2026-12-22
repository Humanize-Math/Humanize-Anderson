import Critical.AlarmBridgeOpen
import Critical.AlarmOffScope
import Critical.JointExclusions

/-! The two-point comparison on a prescribed grid follows from
single-point exclusions. The earlier alarm estimates are invoked
only on the selected grid and its actual prefixes. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeRowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace MassRay
variable (b : MassRay W φ m B N) {c v : ℝ} {k : ℕ}

variable {rates : Contact.Rates} {scope : Course (Space Ω) m → Prop}

def clear (c : ℝ) (f : ℕ) :=
  ∀ j < b.r.k, ∀ u, (supply P).real (m.localFault W φ b.p.i b.r b.start.good.2.1.1
    (Along.cube b.p) c f j u) ≤ Real.exp (-(|m.badRate|+12)*b.p.i.length)

def single (c : ℝ) (K f : ℕ) :=
  m.RareHistory W φ b.p.i b.r b.start.good.2.1.1 (Along.cube b.p) c N
    (spread b.p.i K f) (b.p.i.length^f) K

theorem single_at (h : SurveyBounds W φ m (2+1) B scope (|m.badRate|+12))
    (hb : 0 < B) (f : ℕ) :
    ∃ K : ℕ, ∀ᶠ N in atTop, ∀ (b : MassRay W φ m B N) {c : ℝ},
      scope (b.courseAt c) → b.tested c → b.clear c f → b.single c K f := by
  obtain ⟨κ,hκ,T,hs⟩ := h.small
  obtain ⟨d⟩ := h.family
  obtain ⟨K,_,hk⟩ := m.exclusions W φ d.profiles (by norm_num : (0:ℝ) ≤ 2+1) hb hκ hκ
  refine ⟨K,?_⟩
  filter_upwards [hk f,m.history_rare W φ d.profiles (by norm_num : (0:ℝ) ≤ 2+1) hb K f,
    eventually_ge_atTop T,eventually_gt_atTop (0:ℝ)] with N he hr hl hn
  intro b c hc ht hf
  have hp := h.origin _ hc
  have hi := hs N b.p.i c b.margin (Along.cube b.p) b.start.good.2.1.1 b.r
    (hl.trans b.p.size.length.ge) hc
  have hu := he (x := b.margin) (c := c) (Along.cube b.p) b.start.good.2.1.1 b.r
    hp ht ⟨hi,hf⟩
  exact hr (x := b.margin) (c := c) (Along.cube b.p) b.start.good.2.1.1 b.r
    hp ht hu N hn le_rfl

theorem rows_of_faults (norms : Collar.normalized m) (h : SurveyBounds W φ m (2+1) B scope (|m.badRate|+12))
    (hb : 0 < B) (f : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ N in atTop, ∀ (b : MassRay W φ m B N) {c v : ℝ},
      b.verified c → b.verified v → scope (b.courseAt c) → scope (b.courseAt v) →
      b.clear c f → b.clear v f → b.rows c v a := by
  obtain ⟨K,hK⟩ := single_at h hb f
  obtain ⟨d⟩ := h.family
  refine ⟨max 0 (Ladder.price (2*K)),le_max_left _ _,?_⟩
  filter_upwards [hK,m.compressed W φ d.profiles (2*K),m.price_eventually,
    eventually_ge_atTop (2:ℝ)] with N hs ht hp hn
  intro b c v hc hv hc' hv' hf hg
  have hN : 0 < N := by linarith only [hn]
  have hi : 1 ≤ b.p.i.length := (by linarith only [hn] : (1:ℝ) ≤ N).trans b.p.size.length.ge
  have hd : 1 ≤ spread b.p.i K f := one_le_pow₀ (one_le_pow₀ hi)
  have hc₀ := point_mass b.p.size.length hc.1
  have hv₀ := point_mass b.p.size.length hv.1
  have hu : 0 < b.p.i.length^f := pow_pos b.p.i.length_pos _
  have hx := m.history_rows W φ b.p.i b.r b.start.good.2.1.1 (Along.cube b.p)
    ht b.p.size.length.ge b.start.hl hb hc₀ hv₀ b.principal hN le_rfl hu
    (le_max_right 0 _) hd (hs b hc' hc.2.1 hf) (hs b hv' hv.2.1 hg)
  exact m.rows_of_cluster W φ b.p.i b.r b.start.good.2.1.1 (Along.cube b.p)
    b.start.hl hb b.fit b.principal b.start.good norms hc₀ hv₀ hn
    (hp b.r (by linarith only [hN])) hx

end MassRay
end Critical.Shield.Method.Vary

