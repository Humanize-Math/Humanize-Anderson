import Critical.TransitHeatArray
import Critical.TransitHeatConcentric
import Critical.TransitHeatPaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatLedgerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Shot.Backheat
open scoped ENNReal
open Tangent Tangent.Match Trajectory
open Lifts (MatrixData)

private theorem bill_response {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {f g h : Z → ℝ} {K L M N p : ℝ} (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (hp : 0 ≤ p)
    (hf : Cost μ (fun z => f z^2) L) (hg : Cost μ (fun z => g z^2) M)
    (hh : Cost μ (fun z => h z^2) N) :
    ∃ G : Z → ℝ, (∀ z, (K+f z+p*(g z+2*h z))^2 ≤ G z) ∧
      Cost μ G (2*((K*Real.sqrt (μ.real univ)+L)+(p*M+2*p*N))) := by
  let G z := 2^2*((K^2+f z^2)+(p^2*g z^2+(2*p)^2*h z^2))
  refine ⟨G,?_,bill_scale (bill_add (bill_add (bill_const K) hf (by positivity) hl)
    (bill_add (bill_scale hg p) (bill_scale hh (2*p)) (by positivity) (by positivity))
      (by positivity) (by positivity)) 2⟩
  intro z
  unfold G
  linarith only [sq_nonneg ((K+f z)-p*(g z+2*h z)),sq_nonneg (K-f z),
    sq_nonneg (p*(g z-2*h z))]

namespace Room
variable (h : s.Room w) {i : ℕ} {a D : ℝ} {U : ℕ → (ℕ → Ω) → UnitTorusOperator}
    {X : Tangent.Match.Velocity MatrixData} (hj : j < s.grid.k) (hi : i < j)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "p₀" => s.full_trial (lt_of_le_of_lt hi hj)

def wholePrice (v : Input) (A D M N η P : ℝ) (d : ℕ) :=
  2*((‖kinetic v.2.1‖*Real.sqrt P+(576:ℝ)^4*A^(8+3*d)*(D*P^(63/128:ℝ)))+
    (Real.exp (-η*A)*M+2*Real.exp (-η*A)*N))

theorem fixed_bill (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1)
    {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] (hμ : μ ≤ (ν₀).restrict (h.safe j))
    (hm : AEStronglyMeasurable ((p₀).blockRow h a X (U i)) ((ν₀).restrict (h.safe i))) (hd : 0 ≤ D)
    (he : (p₀).blockNorm h a X (U i) ≤ ENNReal.ofReal D)
    (c : UnitTorus) {d : ℕ} (ht : t₀ ≤ A^d*t₁)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) {Z : (ℕ → Ω) → ℝ}
    (hZ : Cost μ (fun z => Z z^2) N)
    (hb : Cost μ (fun z => ‖h.faceKernel (hi.trans hj)
      (direction (reverseVelocity a w.2.1.2.1 X)) U z‖^2) M)
    (η : ℝ) :
    let v := direction (reverseVelocity a w.2.1.2.1 X)
    ∃ G : (ℕ → Ω) → ℝ, (∀ z, h.nearCost hj hi z v (Shot.combined h v U z) c η (Z z)^2 ≤ G z) ∧
      Cost μ G (wholePrice v A D M N η (μ.real univ) d) := by
  intro v
  have ha := s.pos
  exact bill_response (norm_nonneg (kinetic v.2.1)) (by positivity) hM hN
    (Real.exp_pos (-η*A)).le (h.measured_window hj hi hw hx hμ hm hd he c ht) hb hZ

end Room

end Gauge
end Critical.Shield.Method.Vary
