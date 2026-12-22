import PaperAlignment.EarlierTape
import PaperAlignment.EarlierCells
import Critical.TransitCloudMesh

/-! Transfer the cell bound from the replay to the original samples before specializing the parameters. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierTransferInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Alarm.OffBall Alarm.OffBall.Source
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open scoped ContinuousMap

theorem transfer_history {L c n : ℝ} {i : Cutoff} {a : RealAxis.HeatSymbol} {d : Kinetic} {p : ℕ}
    (hA : 1 ≤ A) (hn : 0 < n) (r : Mesh q.setup A (micro L B i)) (E : Set (Space Ω))
    (hE : ∀ u ∉ E, PolynomialCount r (m.active W φ i r B c d a hn) ((p+4:ℕ):ℝ) K u) :
    ∃ D : Set (ℕ → Ω), MeasurableSet D ∧ (ν₀).real D ≤ (supply P).real E ∧
      ∀ z ∉ D, Cloud.RecentCells r
        (m.masksAt W φ i r d a hn c (restore W z)) r.k ⌈K⌉₊ p := by
  obtain ⟨D,hD,hp,hs⟩ := m.match_masks W φ i r B c d a hn E
  refine ⟨D,hD,hp,?_⟩
  intro z hz
  obtain ⟨u,hu,hv⟩ := hs z hz
  refine Cloud.recent hA ?_ (hE u hu) (Nat.le_ceil K)
  intro l hl y hy
  exact (hv l hl ((r.tiles l).label y)).mp ⟨y,rfl,hy⟩

theorem move_history {t u : ℝ} (r : Mesh q.setup A t) (r' : Mesh q.setup A u)
    (ht : r.t = r'.t) (hk : r.k = r'.k) {n p : ℕ} {F G : ℕ → C(UnitTorus,ℝ)}
    (h : ∀ j, F j = G j) (hf : Cloud.RecentCells r F r.k n p) :
    Cloud.RecentCells r' G r'.k n p := by
  have he : t = u := by rw [← r.start, ← r'.start, ht]
  subst u
  have e : r = r' := by
    cases r
    cases r'
    simp only at ht hk
    cases ht
    cases hk
    rfl
  rwa [← e,← funext h]

#print axioms transfer_history
end Gauge
end Critical.Shield.Method.Vary