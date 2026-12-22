import Critical.TransitCloudResponse
import Critical.TransitCloudGauge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudJointInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


open Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local instance transitCloudJointMeas : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance transitCloudJointBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem Room.measurable_scatter (h : s.Room w) (k n f : ℕ) :
    MeasurableSet {z | ¬ Cloud.CompactPast s.grid (fun l => h.mask l z) k n f A} := by
  have he : Measurable (fun z l => h.mask l z) := measurable_pi_lambda _ fun l =>
    (m.measurable W s.grid h.symbol ⌊A⌋₊ l (h.stage l)).comp (restore_measurable W)
  exact (Cloud.bad_open s.grid k n f A).measurableSet.preimage he

/-- Two independent realizations can restart at a *common* deterministic
candidate on the list. The event priced here is a one-sample event, and
independence is not needed to select the candidate. -/
theorem earlier_common (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {rates : Contact.Rates} {e : TailRange}
    (h : PeelControl W φ q m 2 B J rates e)
    (hb : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ (H+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ∃ (C M c : ℝ) (n : ℕ), 0 ≤ C ∧ 0 < M ∧ 0 < c ∧ 0 < n ∧
    ∀ f : ℕ, 1 ≤ f → ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {k : ℕ}, k ≤ s.grid.k →
      ObservedMesh W φ m B J rates s w k →
      ∀ (g : s.Room w), -w.1 = A → ∃ bad : Set (ℕ → Ω), MeasurableSet bad ∧
      (ν₀).real bad ≤ Real.exp (-H*A) ∧
      ∀ j ≤ k, ∀ hj : j < s.grid.k,
        A^(f+2+2*(2*n))*s.grid.t 0 ≤ s.grid.t (j+1) →
      ∃ pick : Fin (2*n+1) → ℕ,
      (∀ a, pick a < j ∧ A^f*s.grid.t (pick a+1) ≤ s.grid.t (j+1) ∧
          s.grid.t (j+1) ≤ A^(f+2+2*(2*n))*s.grid.t (pick a+1)) ∧
      ∀ y : UnitTorus, ∀ z ∉ bad, ∀ z' ∉ bad, ∃ a, ∃ hi : pick a < j,
        ∀ u, u = z ∨ u = z' → g.Response hj hi u y C (M*Real.exp (-c*A^2)) n := by
  obtain ⟨C,M,c,hC,hM,hc',hr⟩ := response_radius W φ m d B
  obtain ⟨n,hn,hs⟩ := cloud_seen W φ m h hb d hH hc hT hh hk hK hk'
  refine ⟨C,M,c,n,hC,hM,hc',hn,?_⟩
  intro f hf
  filter_upwards [hr,hs (f+2+2*(2*n))] with A ha hu s w k hkg ho g hg
  refine ⟨_,g.measurable_scatter k n (f+2+2*(2*n)),hu s (w := w) hkg ho g hg,?_⟩
  intro j hj hjs ht
  obtain ⟨pick,hp,he⟩ := g.vacancy_pair (J := n) (d := f) hjs hj ht
  refine ⟨pick,hp,?_⟩
  intro y z hz z' hz'
  obtain ⟨a,hv⟩ := he y z z' (not_not.mp hz) (not_not.mp hz')
  refine ⟨a,(hp a).1,?_⟩
  intro u hu'
  have hA : 1 ≤ A := by linarith only [s.large]
  refine ha g hjs (hp a).1 ((mul_le_mul_of_nonneg_right
    (le_self_pow₀ hA (by omega : f ≠ 0)) (s.grid.pos _).le).trans (hp a).2.1) u y (hv u hu') hj (hp a).2.2 ?_
  rcases hu' with rfl|rfl
  · exact not_not.mp hz
  exact not_not.mp hz'

end Gauge
end Critical.Shield.Method.Vary
