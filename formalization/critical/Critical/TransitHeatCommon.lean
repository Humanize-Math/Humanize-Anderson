import Critical.TransitHeatCascade
import Critical.TransitHeatChoice
import Critical.TransitCloudObserved
import Critical.TransitHeatWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatCommonInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- A common physical restart with all kernel observations restricted to a prescribed
window around the requested point. The order and candidates are independent of
the two noise configurations and the entire direction field. -/
theorem window_common (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ) {b : ℝ} (hb : 0 < b)
    (R : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, L ≤ m.C → (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b R) →
    ∀ {J : ℝ} {rates : Contact.Rates} {e : TailRange},
    PeelControl W φ q m 2 B J rates e → 0 < B → Alarm.Family m →
    ∀ {H : ℝ}, 0 ≤ H → Clipping W φ (H+10) B → TalentiSharpSobolev4 →
    103 < m.H → ∀ {K : ℝ}, 1 ≤ K → 8*(10*q.setup.δ)*K < 1/100 →
    1 < (β/6)^(1/4:ℝ)*K →
    ∃ n : ℕ, 0 < n ∧
    ∀ f : ℕ, 1 ≤ f → ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {k : ℕ}, k ≤ s.grid.k →
      ObservedRecord W φ q m 2 B J rates (s.sample w.2.1) k →
      ∀ (g : s.Room w), -w.1 = A → ∃ bad : Set (ℕ → Ω), MeasurableSet bad ∧
      (ν₀).real bad ≤ Real.exp (-H*A) ∧
      ∀ j ≤ k, ∀ hj : j < s.grid.k,
        A^(f+2+2*(4*n))*s.grid.t 0 ≤ s.grid.t (j+1) →
      ∃ pick : Fin (2*n+1) → ℕ,
      (∀ a, pick a < j ∧ A^f*s.grid.t (pick a+1) ≤ s.grid.t (j+1) ∧
          s.grid.t (j+1) ≤ A^(f+2+2*(4*n))*s.grid.t (pick a+1)) ∧
      ∀ y : UnitTorus, ∀ z ∉ bad, ∀ z' ∉ bad, ∃ a, ∃ hi : pick a < j,
        ∀ u, u = z ∨ u = z' → ∀ (v : Input) (V : ℕ → UnitTorusOperator) (Z : ℝ),
        g.Follows u v V (pick a) j → (∀ l ∈ Finset.Icc (pick a) j, ‖V l‖ ≤ Z) →
        ‖g.vectorRate j u v (V j) y‖ ≤
          A^((f+2+2*(4*n)+2)*(6*n+7)) * g.fixedCost hj hi u v V y η Z := by
  obtain ⟨L,hL⟩ := prepare_window W φ q B hb R hη
  refine ⟨L,?_⟩
  intro m hm hs J rates e h hB d H hH hc hT hh K hk hK hk'
  obtain ⟨C,_,hr⟩ := hL hm hs d
  obtain ⟨n,hn,hp⟩ := cloud_seen W φ m h hB d hH hc hT hh hk hK hk'
  refine ⟨n,hn,?_⟩
  intro f hf
  let d' := f+2+2*(4*n)
  filter_upwards [hr d' n,hp d']
    with A ha hu s w k hkg ho g hg
  obtain ⟨ε,D,κ,l,he₀,hp₀⟩ := ha s
  refine ⟨_,g.measurable_scatter k n d',hu s (w := w) hkg (recorded_cloud s w ho) g hg,?_⟩
  intro j hj hjs ht
  obtain ⟨pick,hp,he⟩ := g.warm_pair (J := n) (d := f) hjs hj ht
  refine ⟨pick,hp,?_⟩
  intro y z hz z' hz'
  obtain ⟨a,hv⟩ := he y z z' (not_not.mp hz) (not_not.mp hz')
  refine ⟨a,(hp a).1,?_⟩
  intro u hu' v V Z heq hZ
  have ha' : 1 ≤ A := by linarith only [s.large]
  rw [pow_mul]
  refine g.local_cascade hjs (hp a).1 u v V he₀ hb.le hp₀ hj ((mul_le_mul_of_nonneg_right
      (le_self_pow₀ ha' (by omega : f ≠ 0)) (s.grid.pos _).le).trans (hp a).2.1)
    (hp a).2.2 ?_ y (hv u hu') heq hZ
  rcases hu' with rfl|rfl
  · exact not_not.mp hz
  exact not_not.mp hz'

end Gauge
end Critical.Shield.Method.Vary
