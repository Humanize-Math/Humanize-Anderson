import Critical.ContactMeanGoal
import Critical.AlarmPairTwo

/-! The retained cut only needs the cap through its own interval.
The last visited interval may still be under examination. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

theorem MeanControl.first (h : MeanControl W φ q m L B J rates e) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ N in atTop, ∀ {scope : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) scope},
      b.p.i.length = N → AdmissibleRecord W φ q m L B J b.p → ∀ r : b.Retained,
      withinCap b.p P (rates.height φ β J * (coupling b.p.i.strength b.p.i.ε)^2) (r.k+1) →
      priorSafe b.p P r.k → r.FirstPrice ∧ r.Peel e.f e.z K e.c := by
  filter_upwards [h K hK,low_quotas rates.L] with N hn hq
  intro scope b he ha r hb hp
  subst N
  have hc := (hq ha.corridor).1
  have H (j : ℕ) (hj : j ≤ r.k) (x : ℝ)
      (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      MeanBound b.p P j x (coupling b.p.i.strength b.p.i.ε) ∧ PeelPoints b.p P j x e.f e.z K e.c := by
    have hu := hj.trans r.prior
    have ht := scan_arc hu (retained_arc r hj hx)
    exact hn b.p rfl ha j (hu.trans b.inside.le) x ht
      ⟨fun i hi => hb i (by omega),fun y hy _ => hb j (by omega) y hy,
        (hb j (by omega) x ht).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
      (fun i hi => hp i (hi.trans_le hj))
  constructor
  · intro j hj x hx
    have hh := (H j hj x hx).1.first
    rw [retained_field ha.origin r hj hx] at hh
    rw [cost_first_zero]
    exact hh.trans hc
  · intro j hj x hx
    have hh := (H j hj x hx).2
    rw [PeelPoints,retained_field ha.origin r hj hx] at hh
    exact hh

end Critical.Shield.Method
