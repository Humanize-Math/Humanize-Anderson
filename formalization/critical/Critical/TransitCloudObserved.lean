import Critical.TransitCloudJoint

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudObservedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


private theorem rebased {t t' : ℝ} (r : Mesh q.setup A t) (h : r.t 0 = t') :
    ({r with start := h} : Mesh q.setup A t').t = r.t ∧
    ({r with start := h} : Mesh q.setup A t').k = r.k := ⟨rfl,rfl⟩
private theorem recorded_cloud_aux {rates : Contact.Rates} {k : ℕ} (s : Gauge W φ m B A)
    (w : Input)
    (r : Mesh q.setup A (micro (2+1) B (record s.pos w.2.1).i))
    (h₁ : r.t = s.grid.t) (h₂ : r.k = s.grid.k)
    (start : Start φ (Seed.copy W 0) q.setup (2+1) B A (record s.pos w.2.1).i)
    (h : ObservedRecord W φ q m 2 B J rates
      (course W φ q m (record s.pos w.2.1) r start (record s.pos w.2.1).c) k) :
    ObservedMesh W φ m B J rates s w k := by
  dsimp only [ObservedMesh]
  exact ⟨r,start.good.2.1.1,h₁,h₂,h⟩

theorem recorded_cloud {rates : Contact.Rates} {k : ℕ} (s : Gauge W φ m B A)
    (w : Input) (h : ObservedRecord W φ q m 2 B J rates (s.sample w.2.1) k) :
    ObservedMesh W φ m B J rates s w k := by

  let x := w.2.1
  have ht := rebased (t' := micro (2+1) B (record s.pos x).i) s.grid (by
    rw [s.grid.start,micro,micro,record_length,record_length])
  exact recorded_cloud_aux s w (s.mesh x) ht.1 ht.2 (s.start x) h

open Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem earlier_observed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {rates : Contact.Rates} {e : TailRange}
    (h : PeelControl W φ q m 2 B J rates e)
    (hb : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ (H+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ∃ (C M c : ℝ) (n : ℕ), 0 ≤ C ∧ 0 < M ∧ 0 < c ∧ 0 < n ∧
    ∀ f : ℕ, 1 ≤ f → ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {k : ℕ}, k ≤ s.grid.k →
      ObservedRecord W φ q m 2 B J rates (s.sample w.2.1) k →
      ∀ (g : s.Room w), -w.1 = A → ∃ bad : Set (ℕ → Ω), MeasurableSet bad ∧
      (ν₀).real bad ≤ Real.exp (-H*A) ∧
      ∀ j ≤ k, ∀ hj : j < s.grid.k,
        A^(f+2+2*(2*n))*s.grid.t 0 ≤ s.grid.t (j+1) →
      ∃ pick : Fin (2*n+1) → ℕ,
      (∀ a, pick a < j ∧ A^f*s.grid.t (pick a+1) ≤ s.grid.t (j+1) ∧
          s.grid.t (j+1) ≤ A^(f+2+2*(2*n))*s.grid.t (pick a+1)) ∧
      ∀ y : UnitTorus, ∀ z ∉ bad, ∀ z' ∉ bad, ∃ a, ∃ hi : pick a < j,
        ∀ u, u = z ∨ u = z' → g.Response hj hi u y C (M*Real.exp (-c*A^2)) n := by
  obtain ⟨C,M,c,n,hC,hM,hc',hn,hs⟩ := earlier_common W φ m h hb d hH hc hT hh hk hK hk'
  refine ⟨C,M,c,n,hC,hM,hc',hn,?_⟩
  intro f hf
  filter_upwards [hs f hf] with A ha s w k hbound hobs
  exact ha s (w := w) hbound (recorded_cloud s w hobs)

end Gauge
end Critical.Shield.Method.Vary
