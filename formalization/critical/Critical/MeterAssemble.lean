import Critical.MeterDiagonal
import Critical.MeterScreenDiff

/-! Assemble the observations from the velocity of the physical matrix,
the directional estimate and agreement of the two boundary fields. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalAssembleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


theorem DiagonalTest.reading
    {f : ∀ {A}, Gauge W φ m B A → Input → ℝ}
    {b : ∀ {A}, Gauge W φ m B A → Input → State → ℝ}
    (h : DiagonalTest W φ m B J R N r f b)
    {d : ℝ} {Y : ∀ {M}, Gauge W φ m B M → State → ℕ → ℝ}
    (hn : 0 < N) (hd : 0 < d)
    (hg : ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
      ⌊A⌋₊ = n → A ≤ -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
      ∀ a : State, |b g w a| ≤ sensitivity r.K N r.δ d * ‖kinetic a‖)
    (hc : ∀ {L A M : ℝ} (g : Gauge W φ m B A) (v : Gauge W φ m B M)
      {x z : State}, N ≤ A → A ≤ M → M ≤ L → L ≤ 2*N → M ≤ (⌊A⌋₊:ℝ)+1 →
      Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*L) R →
      ∀ i < (v.sample x).r.k, -N/100 ∈ (v.sample x).r.arc i →
        |Y v x i - f g (-M,x,z)| ≤ fieldCost r.K N r.c/4) :
    Nonempty (MovingRead W φ m B J R N r d Y) := by
  refine ⟨⟨f,?_,hc⟩⟩
  intro n L A g w he hA hl hs
  obtain ⟨h₁,h₂⟩ := h g he hA hl hs
  refine ⟨h₁,?_⟩
  intro h₃ h₄
  obtain ⟨h₅,h₆,h₇⟩ := h₂ h₃ h₄
  refine ⟨h₅,h₆,?_⟩
  intro a ha hu
  exact (h₇ a ha hu).moving (by linarith only [r.size]) hn hd (hg g he hl h₄ hs a) hu

theorem DiagonalTests.checks (h : DiagonalTests W φ m B J R N r)
    (hn : 0 < N)
    (hg : ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
      ⌊A⌋₊ = n → A ≤ -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
      ∀ a : State, |g.clockShift N w a| ≤ sensitivity r.K N r.δ 1 * ‖kinetic a‖ ∧
        ∀ i j, |g.matrixShift N w a i j| ≤ sensitivity r.K N r.δ N * ‖kinetic a‖)
    (hs : Gauge.ScreenDiff W φ m B J R N (fieldCost r.K N r.c/4))
    (hf : Gauge.Shift W φ m B J R N ((r.K/N)/2)) :
    MovingChecks W φ m B J R N r := by
  refine ⟨DiagonalTest.reading h.scalar hn zero_lt_one ?_ ?_,?_,hf⟩
  · intro n L A g w he hl hu ht a
    exact (hg g he hl hu ht a).1
  · intro L A M g v x z hA hl hm hL ha hx hv j hj ht
    simp only [Gauge.movingClock,neg_neg]
    exact (hs g v hA hl hm hL ha hx hv j hj ht).1
  intro i l hi
  refine DiagonalTest.reading (h.entries i l hi) hn hn ?_ ?_
  · intro n L A g w he hl hu ht a
    exact (hg g he hl hu ht a).2 i l
  intro L A M g v x z hA hl hm hL ha hx hv j hj ht
  simp only [Gauge.movingEntry,neg_neg]
  exact (hs g v hA hl hm hL ha hx hv j hj ht).2 i l

end Critical.Shield.Method.Vary
