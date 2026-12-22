import Critical.StripStateBox
import Critical.RollingChange

/-! Compactness and validity of the tests at every visited point.
The domain of the velocity field is independent of the actual
trajectory and of the length at which the path entered the stage. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

variable {n : ℕ} {w : ℝ × State × State}
local notation "kept" => Kept W φ m B J R (-β*L) p x

structure Site (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N L : ℝ)
    (n : ℕ) (w : ℝ × State × State) : Prop where
  range : w ∈ Trajectory.stateBox n
  bottom : N ≤ -w.1
  top : -w.1 ≤ L
  short : L ≤ 2*N
  close : dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2
  gauge : ∃ (v : Gauge W φ m B (-w.1)) (l : ℕ), CheckAt v w.2.1 J R (-β*L) l

theorem Site.of_kept (e : Tube W φ m B J R N) (hb : 2*β ≤ 1) (hl : L ≤ 2*N)
    (hx : CheckAt s x J R (-β*L) i) (hj : j < p.n) (ht : t ∈ p.arc j)
    (hu : kept j t) (hn : Trajectory.Slot n (p.time j) (p.time (j+1)))
    (hk : dist (kinetic (p.piece x j t)) (kinetic (p.node x j)) ≤ (1/(n:ℝ)^4)/2) :
    Site W φ m B J R N L n (p.frame x j t) := by
  obtain ⟨h₁,h₂⟩ := StripChain.sizes hj ht
  have hh := e.at_kept hb hl hj ht hu
  refine ⟨?_,h₁,h₂,hl,hk,hh⟩
  have h₀ := (hx.first (p := p) (j := j) hu.1).1.toInside
  rw [p.left] at h₀
  obtain ⟨ht',hp,hm⟩ := hn.box ht
  obtain ⟨_,ha,hb'⟩ := hn.box (left_mem_Icc.mpr (p.le _))
  exact ⟨ht',hu.2.1.toInside.size hp hm,h₀.size ha hb'⟩

theorem slot_index {a b : ℝ} (hn : Trajectory.Slot n a b) (hs : a < b) :
    ⌊-b⌋₊ = n := by
  have hh := hn.strip
  exact Nat.floor_eq_iff (show 0 ≤ -b by linarith only [hh.2,Nat.cast_nonneg (α := ℝ) n]) |>.mpr
    ⟨by linarith only [hh.2],by linarith only [hh.1,hs]⟩

end Critical.Shield.Method.Vary
