import Critical.TransitCloudPolynomial
import Critical.TransitCloudTogether

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudEntryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

/-- Only one earlier heat energy is used, at one of the specified times.
The reference term is retained because the matrix is allowed to move. -/
def restartCost (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator) (η Z : ℝ) :=
  let T := sandwich (h.faceContact (hi.trans hj)) z v.2.1 (V i)
  let H := Real.sqrt (Shot.energy (div_pos (s.grid.pos (i+1))
    (by norm_num : (0:ℝ) < 16)) T)
  ‖kinetic v.2.1‖ + s.grid.t (j+1)*H + Real.exp (-η*A)*(‖T‖+2*Z)

theorem restartCost_nonneg (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator) (η : ℝ) {Z : ℝ} (hZ : 0 ≤ Z) :
    0 ≤ h.restartCost hj hi z v V η Z := by
  have ht := s.grid.pos (j+1)
  unfold restartCost
  positivity

theorem restartCost_bound (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
    {d n : ℕ} {η C ε Z : ℝ} (hZ : 0 ≤ Z) (he : Envelope m A d K η C ε (A^(d+2))) :
    h.cascadeCost hj hi z v V d n K η C ε Z ≤
      A^((d+2)*(6*n+7))*h.restartCost hj hi z v V η Z := by
  rw [pow_mul]
  exact he.total v n (s.grid.pos _).le (s.grid.unit _ hj)
    (Real.sqrt_nonneg _) (norm_nonneg _) hZ
end Room

/-- Polynomial earlier-face control, simultaneously for two environments.
The finite list and the exceptional event do not use the test direction. -/
theorem polynomial_common (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
        A^(f+2+2*(2*n))*s.grid.t 0 ≤ s.grid.t (j+1) →
      ∃ pick : Fin (2*n+1) → ℕ,
      (∀ a, pick a < j ∧ A^f*s.grid.t (pick a+1) ≤ s.grid.t (j+1) ∧
          s.grid.t (j+1) ≤ A^(f+2+2*(2*n))*s.grid.t (pick a+1)) ∧
      ∀ y : UnitTorus, ∀ z ∉ bad, ∀ z' ∉ bad, ∃ a, ∃ hi : pick a < j,
        ∀ u, u = z ∨ u = z' → ∀ (v : Input) (V : ℕ → UnitTorusOperator) (Z : ℝ),
        g.Follows u v V (pick a) j → (∀ l ∈ Finset.Icc (pick a) j, ‖V l‖ ≤ Z) →
        ‖g.vectorRate j u v (V j) y‖ ≤
          A^((f+2+2*(2*n)+2)*(6*n+7)) * g.restartCost hj hi u v V η Z := by
  obtain ⟨L,hL⟩ := cascade_common W φ q B hb R hη
  refine ⟨L,?_⟩
  intro m hm hs J rates e h hB d H hH hc hT hh K hk hK hk'
  obtain ⟨C,M,c,n,hC,hM,hc',hn,hp⟩ := hL hm hs h hB d hH hc hT hh hk hK hk'
  refine ⟨n,hn,?_⟩
  intro f hf
  let d' := f+2+2*(2*n)
  filter_upwards [hp f hf,envelope m n d' R hC hη hM.le hc']
    with A ha hu s w k hkg ho g hg
  obtain ⟨bad,hb',hr,ht⟩ := ha s (w := w) hkg ho g hg
  refine ⟨bad,hb',hr,?_⟩
  intro j hj hjs hjt
  obtain ⟨pick,hp,he⟩ := ht j hj hjs hjt
  refine ⟨pick,hp,?_⟩
  intro y z hz z' hz'
  obtain ⟨a,hi,hv⟩ := he y z hz z' hz'
  refine ⟨a,hi,?_⟩
  intro u hu' v V Z heq hZ
  exact (hv u hu' v V Z heq hZ).trans
    (g.restartCost_bound hjs hi u v V ((norm_nonneg _).trans
      (hZ j (Finset.mem_Icc.mpr ⟨hi.le,le_rfl⟩))) hu)

end Gauge
end Critical.Shield.Method.Vary
