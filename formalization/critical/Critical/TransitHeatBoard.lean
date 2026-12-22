import Critical.TransitHeatExponents

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatBoardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def maskDiscount (v : Input) (β A D : ℝ) :=
  Real.exp (-(β/4)*A) * (‖kinetic v.2.1‖+D+1)

/-- A finite family of actual pre-insertion readings sufficient to
control the derivative at every site of the target level. -/
def Board (h : s.Room w) (hj : j < s.grid.k) (bad : Set (ℕ → Ω)) (f n : ℕ) : Prop :=
  ∃ pick : Fin (2*n+1) → ℕ,
    ∃ hp : ∀ i, pick i < j,
    (∀ i, A^f*s.grid.t (pick i+1) ≤ s.grid.t (j+1) ∧
        s.grid.t (j+1) ≤ A^(f+2+2*(4*n))*s.grid.t (pick i+1)) ∧
    ∀ (a : ℝ) (X : Tangent.Match.Velocity MatrixData), X.1 = 1 →
      let v := direction (reverseVelocity a w.2.1.2.1 X)
      ‖v‖ ≤ Real.exp (8*A) → ∀ {U off}, WindowResponse h U off →
      (∀ i, ∀ l ∈ Finset.Ico (pick i) j, off (l+1)) →
      ∀ {D : ℝ}, 0 ≤ D →
      (∀ i, (s.full_trial (lt_of_le_of_lt (hp i) hj)).blockNorm h a X
        (U (pick i)) ≤ ENNReal.ofReal D) →
      ∀ {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ], μ ≤ (ν₀).restrict (h.safe j) →
      (∀ᵐ z ∂μ, z ∉ bad) → ∀ c : UnitTorus, ∃ G : (ℕ → Ω) → ℝ,
      (∀ z, 0 ≤ G z) ∧ Cost μ G (maskDiscount v β A D) ∧
      ∀ᵐ z ∂μ, |Shot.signal h v U j z c|^2 ≤ G z

theorem board (h : s.Room w) (hj : j < s.grid.k)
    {b C ε κ D : ℝ} {n l k f : ℕ}
    (ha : s.Account (Real.exp (2*A))) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (he : h.Activation (j+1) (Real.exp (-β*A)))
    (hb : 0 < b) (hε : 0 ≤ ε)
    (hp : PreparedWindow s (f+2+2*(4*n)) n b K (heatReserve m) C ε D κ l)
    (hr : ∀ (v : Input) {D : ℝ}, 0 ≤ D →
      localPrice m v A D (Real.exp (2*A)) (heatReserve m) (Real.exp (-β*A))
        (A^((f+2+2*(4*n)+2)*(6*n+7))) j (f+2+2*(4*n)) (2*n+1) ≤ maskDiscount v β A D)
    (hk : j ≤ k) (hf : 1 ≤ f) (ht : A^(f+2+2*(4*n))*s.grid.t 0 ≤ s.grid.t (j+1)) :
    Board h hj {z | ¬ Cloud.CompactPast s.grid (fun l => h.mask l z) k n (f+2+2*(4*n)) A}
      f n := by
  let p := (f+2+2*(4*n)+2)*(6*n+7)
  have h₀ := s.pos
  have h₁ : 1 ≤ A := by linarith only [s.large]
  obtain ⟨pick,hu,hv⟩ := h.warm_pair (J := n) (d := f) hj hk ht
  refine ⟨pick,fun i => (hu i).1,fun i => (hu i).2,?_⟩
  intro a X hx v hh U off hU hO Z hZ hm μ _ hμ hbad c
  have hper : ∀ᵐ z ∂μ, ∀ y, dist y c ≤ Real.sqrt (s.grid.t (j+1)) → ∃ i,
      ∀ (v : Input) (V : ℕ → UnitTorusOperator) (Y : ℝ),
        h.Follows z v V (pick i) j → (∀ l ∈ Finset.Icc (pick i) j, ‖V l‖ ≤ Y) →
        ‖h.vectorRate j z v (V j) y‖ ≤ A^p*h.fixedCost hj (hu i).1 z v V y (heatReserve m) Y := by
    filter_upwards [hbad] with z hz
    intro y _
    have hg : Cloud.CompactPast s.grid (fun l => h.mask l z) k n (f+2+2*(4*n)) A :=
      not_not.mp hz
    obtain ⟨i,hi⟩ := hv y z z hg hg
    refine ⟨i,?_⟩
    intro v V Y hm₁ hm₂
    unfold p
    rw [pow_mul]
    exact h.local_cascade hj (hu i).1 z v V hε hb.le hp hk ((mul_le_mul_of_nonneg_right
      (le_self_pow₀ h₁ (by omega : f ≠ 0)) (s.grid.pos _).le).trans (hu i).2.1)
      (hu i).2.2 hg y (hi z (.inl rfl)) hm₁ hm₂
  obtain ⟨G,hn,hG,hg⟩ := h.rare_signal hj ha hA hw hx hh he hU hμ pick
    (fun i => (hu i).1) (fun i => (hu i).2.2) hZ hm hO c (pow_nonneg h₀.le p) hper
  rw [Fintype.card_fin] at hG
  refine ⟨G,hn,hG.increase ?_ (hr v hZ),hg⟩
  have hu := responseGain_nonneg m
  unfold localPrice
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (wholePrice_nonneg h₀.le hZ (by unfold faceReserve; positivity)
      (by unfold faceReserve; positivity) (Real.exp_pos _).le))

end Room


end Gauge
end Critical.Shield.Method.Vary
