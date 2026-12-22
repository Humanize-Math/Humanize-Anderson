import Critical.StripSignals

/-! The last face is reached with the new gauge, with no transfer
hypothesis at the endpoint in addition to the local comparisons. -/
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

variable {F : ℕ → ℝ × State × State → ℝ} {w : Gauge W φ m B N}
local notation "kept" => Kept W φ m B J R (-β*L) p x

theorem Signals.tests (h : Signals s x J R u i p r F) (e : Tube W φ m B J R N)
    (hf : r.Follows p) (hb : 2*β ≤ 1) (hl : L ≤ 2*N) (hn : N < L)
    (w : Gauge W φ m B N) :
    PairTests s w x J R (-β*L) u i p r kept F := by
  refine ⟨h.toMonitor,fun _ hj => e.closed hf le_rfl h.depart.toCheckAt hj,
    fun _ _ h' => h.depart.toCheckAt.kept_first h',
    fun _ hj _ ht hu => h.within e hf hb hl hj ht hu,?_⟩
  intro j hj hu
  have he : p.time (j+1) = -N := by rw [hj,p.stop]
  have ht : -N ∈ p.arc j := ⟨(p.le j).trans_eq he,he.ge⟩
  have hz : Zone W φ m B (2*J) R (-β*L) N (p.piece x j (-N)) := by
    have hh := (hu.at_time le_rfl ht le_rfl).2
    unfold Active at hh
    rwa [neg_neg] at hh
  have hv := hz.every w (mul_lt_mul_of_neg_left hn (neg_neg_of_pos q.beta))
  obtain ⟨i',hi'⟩ := e.measure le_rfl hz hv hb hn.le hl
  obtain ⟨l,hface,hd⟩ := h.measured _ (by omega : j < p.n) _ ht hu (neg_neg _).symm w hi'.valid hv
  have hx : p.piece x j (-N) = p.node x p.n := by
    exact (congrArg (p.piece x j) he.symm).trans ((p.right x j).trans (congrArg (p.node x) hj))
  have hs : CheckAt w (p.piece x j (-N)) J R (-β*L) l := ⟨hi'.valid,hv,hface⟩
  rw [hx] at hs hd
  exact ⟨l,hs,hd⟩

end Critical.Shield.Method.Vary
