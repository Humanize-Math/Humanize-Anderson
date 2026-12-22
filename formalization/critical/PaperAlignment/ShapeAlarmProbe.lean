import PaperAlignment.ShapeAlarmInterior
import PaperAlignment.PaperParameters
import Critical.TransitResetWalk

/-! A single diagonal test localizes the mass and prevents a first
escape of the scalar measurement. Both bounds are uniform on the closed
shape segment. Only the length threshold depends on the chosen test. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Set Trajectory.Body Vary
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmProbe : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  [StandardBorelSpace Ω] [Nonempty Ω]
open TwoLoop.Return.FinitePart (segment)

theorem segment_probe_interior
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (β : ℝ) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} {m : Method q.setup},
      Family m → 103 < m.H → q.δ ≤ β → β ≤ 10*q.δ → β ≤ 1/100000000 →
      TalentiSharpSobolev4 → m.ReadyBasis (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) (2+1) B →
      ∃ J : ℝ, 0 < J ∧ ∀ᶠ R in atTop, ∀ {ε : ℝ} {w : PAM4D.Grid 4 → ℂ},
      FourierForm.Bounded w → FourierForm.flip w = w → 0 < ε →
      ∀ᶠ L in atTop, ∀ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1),
      ∀ (s : Gauge W (segment φ ψ t ht) m B L) (x : Trajectory.Body),
        Inside L x → matrixCube (G x) (1/Real.sqrt L) → |clock x/L-1| ≤ 2*β/1000 →
        ε ≤ probeTest (stateLaw W (segment φ ψ t ht) L x) MatrixProbe.diag w →
        Trajectory.Body.Safe β J L x ∧ ∃ u, Interior (s.sample x) P R u := by
  filter_upwards [Trajectory.Chart.segment_exclusion φ ψ W β,eventually_gt_atTop (0:ℝ)]
    with B he hb
  intro q m d hh hδ hd hu hT hr
  let J := Outer.threshold (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩)+1
  refine ⟨J,add_pos_of_nonneg_of_pos (Outer.threshold_nonneg _) zero_lt_one,?_⟩
  filter_upwards [segment_interior W φ ψ m J d hh hb hδ hu hT] with R hi
  obtain ⟨K,_,hk⟩ := hi
  intro ε w hw hw' hε
  filter_upwards [he (m := m) (L := 2) (by norm_num) hd d.moving hr hw hw' hε K,hk]
    with L hex henc
  intro t ht s x hx hG hclock htest
  rw [stateLaw,dif_pos s.pos] at htest
  have hm : matrixCube (record s.pos x).G (1/16) := by
    rw [(values s.pos x hx).2.2]
    have h₁ : 1/Real.sqrt L ≤ 1/16 := one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [s.large]))
    exact fun i j => (hG i j).trans h₁
  obtain ⟨hc,hn⟩ := hex ht (record s.pos x) hm htest
  rw [(values s.pos x hx).1,(values s.pos x hx).2.1,record_scale] at hc
  have hsafe : Trajectory.Body.Safe β J L x :=
    ⟨hx,hc,hclock,Prescribed.kinetic_cube_iff.mpr hG⟩
  exact ⟨hsafe,henc ht s x hsafe hn⟩

end Critical.Shield.Method.MeanPath
end
