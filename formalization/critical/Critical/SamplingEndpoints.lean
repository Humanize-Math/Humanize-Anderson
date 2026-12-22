import Critical.MaskPrefix
import Critical.AlarmPrefix
import Critical.LocalBasis

/-! The two statements concerning activation numbers are separated
from the local averaging theorem. Both are evaluated on the same
field law and the same deterministic rule as the insertions. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology FirstContact Shield Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) {β : ℝ}

structure Alarms (B : ℝ) (s : Seed.Plan β) (m : Method s.setup) : Prop where
  basis : m.ReadyBasis φ (q.L+1) B
  terminal : ∀ R : ℝ, 0 < R → ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R →
      Alarm.Numbers W φ m (q.L+1) B (scale i.last) i
        (parameter (q.model φ (Seed.copy W 0)) i b)
        (i.y/i.length - 1) (G := 1) (by intro j k; rw [sub_self,abs_zero]; norm_num)
  recorded : ∀ R : ℝ, 0 < R → ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ (Seed.copy W 0)) i b
      let p := q.point k (q.record i x k)
      q.valid i x k →
        Alarm.Numbers W φ m (q.L+1) B (scale k) p.i p.c
          (p.i.y*Real.sqrt p.G.det/scale k - 1) (matrixCube_of_upper p.symm p.cube)


variable {q φ W u} {B : ℝ} {s : Seed.Plan β} {m : Method s.setup}

theorem Alarms.trials (h : q.Alarms φ W u B s m) (hp : q.SinglePath u)
    (hc : q.Continuation φ (Seed.copy W 0) u)
    (ha : ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      Record.Corridor i.length i →
      ∀ (c : ℝ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      |c-1| ≤ (q.L+1)/i.ε^2 → Seed.Principal (matrixKinetic G hG) →
      Alarm.LocalAverages W φ m (q.L+1) B N i c hG) :
    q.TrialTests φ W u B s m := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp ha
  constructor
  · intro R hR
    filter_upwards [h.terminal R hR,hc.mass_below
      (add_pos_of_nonneg_of_pos q.hL zero_lt_one) R hR,Seed.limit T,Outer.terminal_corridor]
      with i hi hm hs hx
    intro b hb
    exact (hi b hb).trials (ht _ hs.1 i hs.2.1 hs.2.2.1 hx _ _ (hm b hb) Seed.free_principal)
  · intro R hR
    filter_upwards [h.recorded R hR,hp.near hR (by norm_num : (0:ℝ) < 1/16),
      Seed.record_limit T] with j hj hm ht'
    filter_upwards [hj,hm,ht'] with i hi hm' hti
    intro b hb k hk x p hv
    have hlen : p.i.length = scale k := p.size.length
    have hc' : Record.Corridor p.i.length p.i := by rw [hlen]; exact p.size
    exact (hi b hb k hk hv).trials (ht _ (hti k hk) p.i hlen.ge
      (by linarith only [hlen,scale_pos k]) hc' _ _ (Seed.point_mass hlen p.mass)
      (Seed.recorded_principal p (hm' b hb k hk)))

end Critical.Trajectory.Chart
