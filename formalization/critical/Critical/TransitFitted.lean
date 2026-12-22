import Critical.TransitRadius

/-! The same adjusted mass serves at both horizons. The lower
comparison needs only the open part of the interval covered at the
upper horizon, even if the adjustment saturates the radius. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitFittedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


def FitPair (J A : ℝ) (j : ℕ) (p z : Record.Box) : Prop :=
  let k := j+1
  let r := q.point k z
  ∃ t : ℝ, 0 ≤ t ∧ |r.c|+t ≤ q.L*Real.exp (2*scale k) ∧
    |q.localMean φ W d B s m k z - q.localMean φ W d B s m k p| ≤ t/2 ∧
    q.FitInterval φ W d B s m J A k p z t k ∧ q.FitInterval φ W d B s m J A k p z t j

theorem check_pair (hB : 0 < B) (norms : Collar.normalized m)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B)
    (bounds : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) (|m.badRate|+12))
    (screens : Unbalanced.Screens W φ m q.L B (|m.badRate|+13))
    (hρ : 0 < ρ) (o : Half.Readings W φ m q.L B J A ρ f) (hρ' : ρ < 1/2) :
    ∀ᶠ j in atTop, ∀ p z : Record.Box,
      let r := q.point (j+1) z
      let scope := Half.Domain W φ m q.L B J A
      let y := q.align φ W d B s m (j+1) p z
      q.ShortClock r → q.FitPair φ W d B s m J A j p z →
      q.Probed φ W d B s m (q.radialChoice d B s) scope r j y ρ (scale j) (f+1) f ∧
      q.physicalMean φ W d B s m (q.radialChoice d B s) (j+1) r.i r.G y =
        q.localMean φ W d B s m (j+1) p ∧
      q.LineTest φ W d B s m scope r y (j+1) p z ρ (scale j) (f+1) f := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (q.short_probes φ W d B s m hs J A)
  filter_upwards [q.check_align φ W d B s m hB norms bounds screens hρ hρ' o,
    q.check_segment φ W d B s m hs bounds screens hρ o,eventually_ge_atTop j₀] with j hj hl hk
  intro p z r scope y he h
  obtain ⟨t,ht,hu,hv,hh,hh'⟩ := h
  have hn := scale_pos (j+1)
  have hc := h₀ (j+1) (hk.trans (Nat.le_succ j)) r le_rfl (by linarith only [hn]) he
  have ha := hj (j+1) (Nat.le_succ j) le_rfl p z he.1 he.2 t ht hu hv
    (fun hsame => hc _ (fun _ hw => within_mass r (q.point (j+1) p).mass hw) (hh.1 hsame))
  have hy : ∀ c ∈ Ioo (r.c-t) (r.c+t), |c| ≤ q.L*Real.exp (2*scale (j+1)) := by
    intro c hmem
    apply abs_le.mpr
    constructor
    · linarith only [hu,hmem.1,neg_le_abs r.c]
    · linarith only [hu,hmem.2,le_abs_self r.c]
  obtain ⟨hw,h₁,h₂⟩ := ha (fun hne => hc _ hy (hh.2 hne))
  refine ⟨hl j le_rfl (Nat.le_succ j) r (scale_mono (Nat.le_succ j)) ?_ y
    (q.align_bound φ W d B s m _ p z) he (hh'.short φ W hw),h₁,h₂⟩
  rw [scale_succ,mul_comm]

end Critical.Trajectory.Chart
