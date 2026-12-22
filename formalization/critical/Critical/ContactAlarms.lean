import Critical.AlarmPDEPaths
import Critical.SamplingEndpoints

/-! One induction over earlier alarm events gives the probability used
at both types of vertex. The family of admissible courses may depend
on the compact mass interval. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (q : Chart) {β B K : ℝ} (s : Seed.Plan β) (m : Method s.setup)

open Alarm Seed

def RunsIn (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {s : Seed.Plan β} {m : Method s.setup}
    (scope : Course (Space Ω) m → Prop)
    (L B N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) :=
  ∀ hn r, scope (Alarm.physical W φ m L B N i c x hG hn r)

structure Sampled (B R : ℝ) (scope : Course (Space Ω) m → Prop) : Prop where
  terminal : ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R →
      RunsIn W φ scope (q.L+1) B (scale i.last) i
        (parameter (q.model φ (Seed.copy W 0)) i b)
        (i.y/i.length - 1) (G := 1) (by intro j k; rw [sub_self,abs_zero]; norm_num)
  recorded : ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ (Seed.copy W 0)) i b
      let p := q.point k (q.record i x k)
      q.valid i x k →
        RunsIn W φ scope (q.L+1) B (scale k) p.i p.c
          (p.i.y*Real.sqrt p.G.det/scale k - 1) (matrixCube_of_upper p.symm p.cube)

structure AlarmLimits (B : ℝ) : Prop where
  basis : m.ReadyBasis φ (q.L+1) B
  high : 103 < m.H
  tests : ∀ R : ℝ, 0 < R →
    ∃ (scope : Course (Space Ω) m → Prop) (J : ℝ), 1 ≤ J ∧ 8*(10*s.setup.δ)*J < 1/100 ∧
      q.Sampled φ W u s m B R scope ∧ PDEPaths W φ m (q.L+1) B scope J

variable {φ W u q s m}

theorem AlarmLimits.alarms (h : q.AlarmLimits φ W u s m B) (hT : TalentiSharpSobolev4) :
    q.Alarms φ W u B s m := by
  refine ⟨h.basis,?_,?_⟩
  · intro R hR
    obtain ⟨scope,J,hj,hJ,hp,ha⟩ := h.tests R hR
    obtain ⟨T,ht⟩ := ha.uniform hT h.high hj hJ
    filter_upwards [hp.terminal,(Cutoff.length_tendsto (u := u)).eventually
      (eventually_ge_atTop T)] with i hi hi'
    intro b hb
    exact (ht _ _ _ _ _ hi' (hi b hb)).1
  · intro R hR
    obtain ⟨scope,J,hj,hJ,hp,ha⟩ := h.tests R hR
    obtain ⟨T,ht⟩ := ha.uniform hT h.high hj hJ
    filter_upwards [hp.recorded,Seed.record_limit T] with j hj' hs
    filter_upwards [hj',hs] with i hi hh
    intro b hb k hk x p hv
    have hl : T ≤ p.i.length := by rw [p.size.length]; exact hh k hk
    exact (ht _ _ _ _ _ hl (hi b hb k hk hv)).1

end Critical.Trajectory.Chart
