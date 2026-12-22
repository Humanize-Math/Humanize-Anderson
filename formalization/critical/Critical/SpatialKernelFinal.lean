import Critical.SpatialKernelMoving
import Critical.SpatialRead
import Critical.ResetResults

/-! Scale counting for the actual pre-insertion field and its use
in the integer change of mesh.  The bounds on all observation points
follow from the partial profile estimates and the ordinary gap tests. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}

theorem peaks_controlled (h : PeelControl Wn φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (family : Family m)
    (hc : Clipping Wn φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    PeaksControlled Wn φ m L B J (rates.height φ β J) := by
  by_contra hn
  obtain ⟨D,d,v,U,ρ,α,hD,hd,p⟩ := run_peaks hn
  exact no_counterexample hT hD hd (p.failure h hl hb family hc hT hh hk hK hk')

theorem scarcity (h : PeelControl Wn φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (family : Family m)
    (hc : Clipping Wn φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ScarceAt Wn φ m L B J (rates.height φ β J) :=
  scarce_at h hl hb family hc hT hh hk hK hk' (peaks_controlled h hl hb family hc hT hh hk hK hk')

open Method.Vary Reset

theorem incoming_from_peel
    (h : PeelControl Wn φ q m 2 B J rates e)
    (hb : 0 < B) (family : Family m)
    (hc : Clipping Wn φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K)
    (hR : 0 < R) (hA : 6*R ≤ rates.height φ β J)
    (hG : ∀ᶠ M in atTop, Nonempty (Gauge Wn φ m B M))
    (hr : ∀ᶠ M in atTop, ∀ (s : Gauge Wn φ m B M) {x},
      Trajectory.Body.Safe β J M x → Reliable (s.sample x) P (rates.height φ β J)) :
    ∀ᶠ N in atTop, IncomingFacts Wn φ m B J R N := by
  have hs := (scarcity h (by norm_num) hb family hc hT hh hk hK hk').scarce
  exact Reset.incoming rates hR hA hG hr hs.physical hs.fixed

end Critical.Shield.Spatial
