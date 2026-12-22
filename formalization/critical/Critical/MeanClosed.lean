import Critical.MeanSetup
import Critical.PairSourceInput

/-! The covariance at each point is estimated using the supremum of
the earlier projected mean. All constants are fixed before the
cutoff and before the first crossing. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance meanClosedFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000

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

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}


theorem covariance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J A : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) (he : e.z ≤ 1) :
    Covariance W φ m L B J A e := by
  obtain ⟨K,D,hK,hD,h⟩ := pair_input W φ m L J hm hmv hb he (cap_pos A).le
  refine ⟨K,D,hK,hD,?_⟩
  unfold During
  filter_upwards [h] with N hn
  intro a ha hr j hj t ht hc hp hu
  refine hn a ha hr j hj t ht hp hu ?_
  intro l hl s hs hst
  exact cap_bound hr hmv (hl.trans_lt hj) (fun i hi => hp _ (hi.trans_le hl)) hs
    (earlier hc hl hs hst)

theorem first (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (r : Contact.Rates)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) (he : e.z ≤ 1) :
    PointCut.FirstStep W φ m L B J r e :=
  first_step W φ m L B J r hm hmv he (covariance W φ m L J _ hm hmv hb he)

theorem peel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) :
    ∀ᶠ l in atTop, ∀ e : TailRange, e.z ≤ 1 →
      PointCut.PointStep W φ m L B J (rateAt l) e →
      PeelControl W φ q m L B J (rateAt l) e := by
  obtain ⟨D,_,h⟩ := pair_step W φ m L J hm hmv hb
  filter_upwards [eventually_ge_atTop D] with l hl
  intro e he hp
  exact PointCut.control (first W φ m L J _ hm hmv hb he) hp
    (h _ e (hl.trans (le_max_right _ _)) he)

end MeanPath
end Critical.Shield.Method
