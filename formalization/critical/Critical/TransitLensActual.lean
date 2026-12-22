import Critical.TransitLensRules
import Critical.TransitBorderResult
import Critical.TransitGateActual

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLensActualInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


def LensWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R α : ℝ) (r : Rules) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
    LawRays W φ m B J R N Z D α r

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem lens_windows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (β : ℝ) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), m.ReadyBasis φ (2+1) B →
    Trajectory.Chart.SeedRange φ (Seed.copy W 0) β 2 B → Family m → 103 < m.H →
    0 < B → β ≤ 10*q.δ → q.δ ≤ β → β ≤ 1/100000000 → TalentiSharpSobolev4 →
    OffBall.Clipping W φ 64 B → ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {C α : ℝ},
    10*α ≤ Critical.Budget.tau Critical.Budget.a → ∀ r : Rules,
    LensWindow W φ m B J R α (observe W φ m B J R
      (observe W φ m.half B J R (observeTests W φ m B J R C α r))) := by
  filter_upwards [Border.reset_rays W φ β] with B hB q m hready hs d hh hb hd hδ hu hT hc
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh])
      (zero_le_one.trans hK)) hk
  have hg := gate_gauges m hd hs
  obtain ⟨l,hl⟩ := (uniform_closed W φ m 2 (by norm_num) d hb hT).exists
  filter_upwards [eventually_gt_atTop (100*(radialPrice m P (rateAt l)+1)),
    eventually_ge_atTop (40:ℝ),Gauge.uniform W φ m d hh hb hδ hu hT] with R hR hr hw
  have hp : 0 < R := by linarith only [hr]
  filter_upwards [large_height φ (rateAt l) q.beta (2*R),hw] with J hJ hworks C α ha r
  have hA : 6*R ≤ (rateAt l).height φ β J := by linarith only [hJ,hp]
  obtain ⟨e,h,hmean⟩ := hl J
  have hi := inward (by norm_num) hb d hh hK hk' hT h (hmean K hm)
  have hg' := Spatial.incoming_from_peel h hb d hc hT hh hK hk' hm hp hA hg (by
    filter_upwards [hi] with M hi
    intro g x hx
    exact (hi _ (g.at_length x) (g.valid hx) R hR hr hA).reliable)
  exact hB m hready hs hu hd hr hg' (hworks.mono fun _ hw g => (hw g).1) ha
    (face_rays hu hg J R C α r)

end Critical.Shield.Method.Vary
