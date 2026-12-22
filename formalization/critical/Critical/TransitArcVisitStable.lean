import Critical.TransitArcVisitNear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVisitStableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent

open Lens.FixedTrack



namespace VisitProbe

def Stable (s : Gauge W φ m B A) (h : s.Room w) (v : Input) (N : ℝ) (u : Input) :=
  stably s h v N none u ∧ ∀ k, lowProbe k → stably s h v N (some k) u

open TwoLoop.Return

theorem stable (hw : ∀ᶠ u in 𝓝 w, s.Room u) (b : s.Account (Real.exp (2*A)))
    (g : Gauge W φ m B N) (hb : β ≤ 1/2) (he : ⌊A⌋₊ = ⌊N⌋₊)
    (hn : 4*crudePrice m + 1 ≤ N) (hl : N ≤ A) (hu : A ≤ N+1)
    (hv : ‖v‖ ≤ Real.exp (10*N)) :
    ∀ᶠ u in 𝓝 w, Stable s hw.self_of_nhds v N u := by
  have hh (k : Option (Grid 4)) (hk : lowProbe (k.getD 0)) :=
    near hk hw b g hb he hn hl hu hv
  have hp : ∀ᶠ u in 𝓝 w, ∀ i j, stably s hw.self_of_nhds v N
      (some (Difference.direction i j)) u ∧ stably s hw.self_of_nhds v N
      (some (-Difference.direction i j)) u :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hh _ (.inr ⟨i,j,.inl rfl⟩)).and (hh _ (.inr ⟨i,j,.inr rfl⟩))
  filter_upwards [hp,hh (some 0) (.inl rfl),hh none (.inl rfl)] with u hu hz h
  refine ⟨h,?_⟩
  intro k hk
  rcases hk with rfl|⟨i,j,rfl|rfl⟩
  · exact hz
  · exact (hu i j).1
  exact (hu i j).2

theorem Stable.transfer {h : s.Room w} (hr : Stable s h v N u)
    {t' : Gauge W φ m.half B N} (p : s.Shot y) (p' : t'.Shot y)
    (hu : ∀ᶠ u' in 𝓝 u, t'.Room u') (hl : -N ≤ y) (hy : y < -β*N)
    (ht : RealAxis.HeatSymbol.time (-y) ≤ β/2/2)
    (b' : t'.Account (Real.exp (2*N)))
    (hs : (ν₀).real (h.safe (s.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hs' : (ν₀).real (hu.self_of_nhds.safe (t'.grid.firstFace y))ᶜ ≤
      Real.exp (-(crudePrice m.half+2)*N))
    {a b : ℝ} (hd : p.HarmonicSigned h v a)
    (ha : a + 9*Real.exp (-(N/2)) ≤ b) : p'.HarmonicSigned hu.self_of_nhds v b := by
  let d : s.VisitProbe := ⟨y,p⟩
  refine ⟨?_,?_⟩
  · have he : |p.harmonicMixed h v - p'.harmonicMixed hu.self_of_nhds v| ≤
        9*Real.exp (-(N/2)) := hr.1 d t' p' hu hl hy ht b' hs hs'
    apply abs_le.mpr
    constructor <;> linarith only [ha,(abs_le.mp he).1,(abs_le.mp he).2,
      (abs_le.mp hd.mixed).1,(abs_le.mp hd.mixed).2]
  obtain ⟨c,hc⟩ := hd.field
  refine ⟨c,fun k hk => ?_⟩
  have he : |p.harmonicMean h v k - p'.harmonicMean hu.self_of_nhds v k| ≤
      9*Real.exp (-(N/2)) := hr.2 k hk d t' p' hu hl hy ht b' hs hs'
  apply abs_le.mpr
  constructor <;> linarith only [ha,(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp (hc k hk)).1,(abs_le.mp (hc k hk)).2]

end VisitProbe
end Gauge
end Critical.Shield.Method.Vary
