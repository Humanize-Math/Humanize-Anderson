import PaperAlignment.SecantMixed

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantStripEndpointsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



open Reset

variable {q' : Plan β} {m' : Method q'.setup} {v' : Gauge W φ m' B L}
variable [StandardBorelSpace Ω] [Nonempty Ω]

def StripEndpoint (v : Gauge W φ m B L) (N J R ε : ℝ) (n : ℕ) (b x : State) : Prop :=
  Trajectory.Body.Safe β J L x ∧ Through (v.sample x) P (-β*N) R ∧
  ‖kinetic b - kinetic x‖ ≤ (n:ℝ)^(-ε)

theorem StripEndpoint.read {n : ℕ} (h : v.StripEndpoint N J R ε n b x)
    (hn : 4 ≤ N) (hl : N ≤ L) (hn' : L ≤ (n:ℝ)+1) (he : 0 < ε) :
    x ∈ v.ReadingDomain N J R (ε/2) b := by
  refine ⟨h.1,fun i hi y hy hu => h.2.1 i hi y hy
    (hu.trans (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.beta.le))),h.2.2.trans ?_⟩
  have hp : 0 < N := by linarith only [hn]
  have h₀ : (0:ℝ) < n := by linarith only [hn,hl,hn']
  have hs : N ≤ (n:ℝ)^2 := by nlinarith only [hn,hl,hn',sq_nonneg ((n:ℝ)-1)]
  have hh := Real.rpow_le_rpow_of_nonpos hp hs (neg_nonpos.mpr (half_pos he).le)
  rw [←Real.rpow_natCast_mul h₀.le,show (↑(2:ℕ):ℝ)* -(ε/2) = -ε by push_cast;ring] at hh
  exact hh

def StripComparison (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup) (B δ ε : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ D > (0:ℝ),
    ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L) (v' : Gauge W φ m' B L), N ≤ L → L ≤ 2*N →
      ∀ n : ℕ, L ∈ Icc (n:ℝ) (n+1) →
      ∀ b p z : State, v.StripEndpoint N J R ε n b p → v'.StripEndpoint N J R ε n b z →
      ‖(entries (v'.frozenMatrix N (facePoint L z) b) - entries (v.frozenMatrix N (facePoint L p) b)) -
        (kinetic z-kinetic p)‖ +
      N⁻¹*|(v'.frozenClock N (facePoint L z) b-v.frozenClock N (facePoint L p) b)-(clock z-clock p)| ≤
        D*N^(-δ)*(‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p|) + Real.exp (-(1/800)*N)

theorem MixedSecants.strip (h : MixedSecants W φ m m' B δ ξ)
    (he : 0 < ε) (hx : 2*ξ+δ ≤ ε/2) :
    StripComparison W φ m m' B δ ε := by
  filter_upwards [h] with R hR
  obtain ⟨_,hJ⟩ := hR.exists
  filter_upwards [hJ] with J h₀
  obtain ⟨D,hD,hd⟩ := h₀ (ε/2) (half_pos he) hx
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,eventually_ge_atTop (4:ℝ)] with N h₁ hn L v v' hl hu n hs b p z hp hz
  exact h₁ v v' hl hu b p z (hp.read hn hl hs.2 he) (hz.read hn hl hs.2 he)

end Gauge
end Critical.Shield.Method.Vary
