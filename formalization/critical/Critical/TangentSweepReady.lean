import Critical.TangentSweepSparse
import Critical.TangentSweepGrowth
import Critical.TangentSweepFees
import Critical.TangentSweepFollow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepReadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)

open Shot Alarm.OffBall Spatial.Gate
variable [StandardBorelSpace Ω] [Nonempty Ω]


open Slice
structure SweepData (s : Gauge W φ m B A) (J R : ℝ) (n : ℕ) (K : ℝ) : Prop where
  large : 40000 ≤ A
  balance : Slice.Balance s K
  wall : Wall s K
  sharp : SweepSharp s
  rate : SweepRate s K
  gain : annularGain A 64 ≤ Real.exp (13*A)
  source : ∀ {w : Input} (h : s.Room w), (∀ᶠ u in 𝓝 w, s.Room u) → A ≤ -w.1 →
    Even.Bound ν₀ 128 h.firstWeight (Real.exp (9*A))
  price : ∀ v, A^(2*n+9)*sweepBudget m A +
    sweepRaw m A*Real.exp (-((historyExponent m+256)*A)) ≤ thermalBudget β A v
  sparse : ∀ {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u), w ∈ Plate β J A →
    ∀ {y : ℝ} (_p : s.Shot y), y ≤ -β*A → s.BeforeShot w y (2*R) →
    ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-(6*(sweepDepth m).val)*A) ∧
      ∀ z ∉ E, hw.self_of_nhds.SweepFull (s.grid.firstFace y) n z

def SweepReady (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R A : ℝ) : Prop :=
  ∀ s : Gauge W φ m B A, ∃ (n : ℕ) (K : ℝ), SweepData s J R n K

theorem sweep_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {H : ℝ} (h : HeatSource W φ m B H) (hc : Clipping W φ (64*(sweepDepth m).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ 2*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop, SweepReady W φ m B J R A := by
  obtain ⟨K,hw,hl⟩ := h.probes
  obtain ⟨u,hu'⟩ := hl.exists
  have hk : 0 ≤ K := (norm_nonneg _).trans (hu' 0 0)
  obtain ⟨U,ht⟩ := walls W φ m B zero_lt_one K hk hw hl hf
  filter_upwards [sweep_sparse W φ m hb hf (ζ₀:=sweepDepth m) hc hT hh hδ hu hg] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨n,hs⟩ := hJ
  filter_upwards [eventually_ge_atTop (40000:ℝ),Slice.balance W φ m B U,ht,
    sweep_sharp W φ m B zero_lt_one K hw hl hf,sweep_rate (K:=U) W φ m B,
    annularGain_large 64,Room.weight_high (by decide : (0:ℕ) < 128) W φ m B,
    sweep_refund m (2*n+9),hs] with A ha hb hw hh hr hg hu hp hs s
  exact ⟨n,U,ha,hb s,hw s,hh s,hr s (hw s).size,hg,
    fun h hw hl => hu h hw (by linarith only [s.pos,hl]),hp,
    fun hw hP _ p hyl hshot => hs hw hP p hyl hshot⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
