import Critical.TransitCloudObserved
import Critical.TransitCloudRun

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudTogetherInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The selected common face is independent of the direction. At each
endpoint all intervening local responses have now been eliminated. -/
theorem cascade_common (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ) {b : ℝ} (hb : 0 < b)
    (R : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, L ≤ m.C → (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b R) →
    ∀ {J : ℝ} {rates : Contact.Rates} {e : TailRange},
    PeelControl W φ q m 2 B J rates e → 0 < B → Alarm.Family m →
    ∀ {H : ℝ}, 0 ≤ H → Clipping W φ (H+10) B → TalentiSharpSobolev4 →
    103 < m.H → ∀ {K : ℝ}, 1 ≤ K → 8*(10*q.setup.δ)*K < 1/100 →
    1 < (β/6)^(1/4:ℝ)*K →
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
        ∀ u, u = z ∨ u = z' → ∀ (v : Input) (V : ℕ → UnitTorusOperator) (Z : ℝ),
        g.Follows u v V (pick a) j → (∀ l ∈ Finset.Icc (pick a) j, ‖V l‖ ≤ Z) →
        ‖g.vectorRate j u v (V j) y‖ ≤
          g.cascadeCost hj hi u v V (f+2+2*(2*n)) n R η C (M*Real.exp (-c*aperture A n)) Z := by
  obtain ⟨L,hL⟩ := late_interior W φ q B hb R hη
  refine ⟨L,?_⟩
  intro m hm hs J rates e h hB d H hH hc hT hh K hk hK hk'
  obtain ⟨C,M,c,hC,hM,hc',hr⟩ := hL hm hs d
  obtain ⟨n,hn,hp⟩ := cloud_seen W φ m h hB d hH hc hT hh hk hK hk'
  refine ⟨C,M,c,n,hC,hM,hc',hn,?_⟩
  intro f hf
  let d' := f+2+2*(2*n)
  filter_upwards [hr,hp d',eventually_ge_atTop (4*((n:ℝ)+1))]
    with A ha hu hA s w k hkg ho g hg
  refine ⟨_,g.measurable_scatter k n d',hu s (w := w) hkg (recorded_cloud s w ho) g hg,?_⟩
  intro j hj hjs ht
  obtain ⟨pick,hp,he⟩ := g.vacancy_pair (J := n) (d := f) hjs hj ht
  refine ⟨pick,hp,?_⟩
  intro y z hz z' hz'
  obtain ⟨a,hv⟩ := he y z z' (not_not.mp hz) (not_not.mp hz')
  refine ⟨a,(hp a).1,?_⟩
  intro u hu' v V Z heq hZ
  have ha' : 1 ≤ A := by linarith only [s.large]
  refine g.cascade_bound hjs (hp a).1 u v V hC (by positivity) (aperture_large hA)
    (ha s n) hj ((mul_le_mul_of_nonneg_right
      (le_self_pow₀ ha' (by omega : f ≠ 0)) (s.grid.pos _).le).trans (hp a).2.1)
    (hp a).2.2 ?_ y (hv u hu') heq hZ
  rcases hu' with rfl|rfl
  · exact not_not.mp hz
  exact not_not.mp hz'

end Gauge
end Critical.Shield.Method.Vary
