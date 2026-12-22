import Critical.TransitHeatSignal
import Critical.TransitHeatActivation
import Critical.TransitHeatOffsets

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatAlarmInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable (h : s.Room w) {Q R : ℝ} {a D : ℝ} {U : ℕ → (ℕ → Ω) → UnitTorusOperator}
    {X : Tangent.Match.Velocity MatrixData} (hj : j < s.grid.k)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "t₀" => s.grid.t (j+1)
local notation "n₀" => (((j+1:ℕ):ℝ)*(2*(1+faceReserve m (crudePrice m) A+faceReserve m (crudePrice m) A)))


def localPrice (m : Method q.setup) (v : Input) (A D Q η R F : ℝ) (j d n : ℕ) :=
  let Z := (((j+1:ℕ):ℝ)*(2*(1+faceReserve m (crudePrice m) A+faceReserve m (crudePrice m) A)))
  (n:ℝ)*((responseGain m*F)*wholePrice v A D ((Q^3)^14*Z) Z η R d)

/-- Retain the probability of one actual cell. The sum over all sites is
avoided by using the cell containing the evaluation point. -/
theorem rare_signal (ha : s.Account Q) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1)
    (hv : ‖(direction (reverseVelocity a w.2.1.2.1 X))‖ ≤ Real.exp (8*A)) (he : h.Activation (j+1) R)
    {off : ℕ → Prop} (hu : WindowResponse h U off)
    {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] (hμ : μ ≤ (ν₀).restrict (h.safe j))
    {I : Type} [Fintype I] (pick : I → ℕ) {d : ℕ} (hp : ∀ i, pick i < j)
    (ht : ∀ i, t₀ ≤ A^d*s.grid.t (pick i+1)) (hd : 0 ≤ D)
    (hm : ∀ i, (s.full_trial (lt_of_le_of_lt (hp i) hj)).blockNorm h a X
      (U (pick i)) ≤ ENNReal.ofReal D)
    (hs : ∀ i, ∀ l ∈ Finset.Ico (pick i) j, off (l+1))
    (c : UnitTorus) {η F : ℝ} (hf : 0 ≤ F)
    (hc : ∀ᵐ z ∂μ, ∀ y, dist y c ≤ Real.sqrt t₀ → ∃ i,
      ∀ (v : Input) (V : ℕ → UnitTorusOperator) (Z : ℝ),
        h.Follows z v V (pick i) j → (∀ l ∈ Finset.Icc (pick i) j, ‖V l‖ ≤ Z) →
        ‖h.vectorRate j z v (V j) y‖ ≤ F*h.fixedCost hj (hp i) z v V y η Z) :
    ∃ G : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ G z) ∧
      Cost μ G (localPrice m (direction (reverseVelocity a w.2.1.2.1 X)) A D Q η R F j d (Fintype.card I)) ∧
      ∀ᵐ z ∂μ, |Shot.signal h (direction (reverseVelocity a w.2.1.2.1 X)) U j z c|^2 ≤ G z := by
  obtain ⟨E,hE,hpE,hzero⟩ := h.mask_support he (hμ.trans Measure.restrict_le_self) c
  have hres : μ.restrict E ≤ (ν₀).restrict (h.safe j) := Measure.restrict_le_self.trans hμ
  obtain ⟨G,hn,hG,hg⟩ := h.signal_bill hj ha hA hw hx hv
    (fun l hl => hu.size _ (hl.trans hj.le)) hres pick hp ht hd
    (fun i => ⟨hu.measured _ (lt_of_le_of_lt (hp i) hj) a X hx,hm i⟩)
    (fun i => hu.carry hj.le (hs i) _) c hf (ae_restrict_of_ae hc)
  let v := (direction (reverseVelocity a w.2.1.2.1 X))
  have hz (z) (hz : z ∉ E) : Shot.signal h v U j z c = 0 := hzero _ hz _ _
  have hn₀ : 0 ≤ n₀ := by unfold faceReserve; positivity
  have hq := ha.pos
  have h₀ : 0 ≤ (Q^3)^14*n₀ := by positivity
  have h₁ := wholePrice_nonneg (v := v) (d := d) (η := η)
    s.pos.le hd h₀ hn₀ (show 0 ≤ (μ.restrict E).real univ from measureReal_nonneg)
  have h₂ := wholePrice_increase (v := v) (d := d) (η := η)
    (M := (Q^3)^14*n₀) (N := n₀) s.pos.le hd measureReal_nonneg hpE
  have hr := mul_nonneg (responseGain_nonneg m) hf
  exact release_sensor hE hz hn (hG.increase (mul_nonneg (by positivity) (mul_nonneg hr h₁))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hr) (by positivity))) hg

end Room


end Gauge
end Critical.Shield.Method.Vary
