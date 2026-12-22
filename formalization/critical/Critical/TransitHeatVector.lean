import Critical.TransitHeatCaps
import Critical.TransitHeatSelect

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatVectorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable (h : s.Room w) {Q H : ℝ} {a D : ℝ} {U : ℕ → (ℕ → Ω) → UnitTorusOperator}
    {X : Tangent.Match.Velocity MatrixData} (hj : j < s.grid.k)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "t₀" => s.grid.t (j+1)
local notation "n₀" => (((j+1:ℕ):ℝ)*(2*(1+faceReserve m H A+faceReserve m H A)))

/-- Subevent version of the activation estimate. The activation probability
is retained with exponent 63/128 and no covering number for the whole torus
enters the estimate. -/
theorem envelope_bill (ha : s.Account Q) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1) (hv : ‖(direction (reverseVelocity a w.2.1.2.1 X))‖ ≤ Real.exp (8*A))
    (hU : ∀ l ≤ j, Cost ν₀ (fun z => ‖U l z‖^2) (Real.exp (H*A)))
    {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] (hμ : μ ≤ (ν₀).restrict (h.safe j))
    {I : Type} [Fintype I] (pick : I → ℕ) {d : ℕ} (hp : ∀ i, pick i < j)
    (ht : ∀ i, t₀ ≤ A^d*s.grid.t (pick i+1)) (hd : 0 ≤ D)
    (hm : ∀ i, let p := s.full_trial (lt_of_le_of_lt (hp i) hj)
      AEStronglyMeasurable (p.blockRow h a X (U (pick i))) ((ν₀).restrict (h.safe (pick i))) ∧
      p.blockNorm h a X (U (pick i)) ≤ ENNReal.ofReal D)
    (hs : ∀ i, Shot.Propagates h (direction (reverseVelocity a w.2.1.2.1 X)) U (pick i) j)
    (c : UnitTorus) {η F : ℝ}
    {E : (ℕ → Ω) → ℝ} (hen : ∀ z, 0 ≤ E z)
    (hc : ∀ᵐ z ∂μ, ∀ (Z : ℝ),
        (∀ i, h.Follows z (direction (reverseVelocity a w.2.1.2.1 X)) (Shot.combined h (direction (reverseVelocity a w.2.1.2.1 X)) U z) (pick i) j) →
        (∀ l ≤ j, ‖Shot.combined h (direction (reverseVelocity a w.2.1.2.1 X)) U z l‖ ≤ Z) →
        ∃ i, E z ≤ F*h.nearCost hj (hp i) z (direction (reverseVelocity a w.2.1.2.1 X)) (Shot.combined h (direction (reverseVelocity a w.2.1.2.1 X)) U z) c η Z) :
    ∃ G : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ G z) ∧
      Cost μ G ((Fintype.card I:ℝ)*(F*wholePrice (direction (reverseVelocity a w.2.1.2.1 X)) A D ((Q^3)^14*n₀) n₀ η (μ.real univ) d)) ∧
      ∀ᵐ z ∂μ, E z^2 ≤ G z := by
  obtain ⟨Z,hZ,hz,hy⟩ := h.window_cap ha hA hw hv hj.le hU
  have hn := hZ.restrict (fun _ => sq_nonneg _) hμ
  have hm₀ : 0 ≤ n₀ := by unfold faceReserve; positivity
  have hq := ha.pos
  have hm₁ : 0 ≤ (Q^3)^14*n₀ := by positivity
  let f (i : I) (z : ℕ → Ω) := h.nearCost hj (hp i) z (direction (reverseVelocity a w.2.1.2.1 X)) (Shot.combined h (direction (reverseVelocity a w.2.1.2.1 X)) U z) c η (Z z)
  refine choices (f := f) ?_ hen ?_
  · intro i
    have hh := h.measured_face hj (hp i) hw hx (U := U) hμ (hm i).1
    have hb := window_norm hh hn (fun z => hy z _ (hp i))
    exact h.fixed_bill hj (hp i) hw hx hμ (hm i).1 hd (hm i).2 c (ht i) hm₁ hm₀ hn hb η
  have he := ae_all_iff.mpr (fun i => ae_mono hμ (Shot.Propagates.along h (hs i)))
  filter_upwards [hc,he] with z hzc hze
  exact hzc (Z z) hze (hz z)

theorem vector_bill (ha : s.Account Q) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1) (hv : ‖(direction (reverseVelocity a w.2.1.2.1 X))‖ ≤ Real.exp (8*A))
    (hU : ∀ l ≤ j, Cost ν₀ (fun z => ‖U l z‖^2) (Real.exp (H*A)))
    {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] (hμ : μ ≤ (ν₀).restrict (h.safe j))
    {I : Type} [Fintype I] (pick : I → ℕ) {d : ℕ} (hp : ∀ i, pick i < j)
    (ht : ∀ i, t₀ ≤ A^d*s.grid.t (pick i+1)) (hd : 0 ≤ D)
    (hm : ∀ i, let p := s.full_trial (lt_of_le_of_lt (hp i) hj)
      AEStronglyMeasurable (p.blockRow h a X (U (pick i))) ((ν₀).restrict (h.safe (pick i))) ∧
      p.blockNorm h a X (U (pick i)) ≤ ENNReal.ofReal D)
    (hs : ∀ i, Shot.Propagates h (direction (reverseVelocity a w.2.1.2.1 X)) U (pick i) j)
    (c : UnitTorus) {η F : ℝ} (hf : 0 ≤ F)
    (hc : ∀ᵐ z ∂μ, ∃ i, ∀ (v : Input) (V : ℕ → UnitTorusOperator) (Z : ℝ),
        h.Follows z v V (pick i) j → (∀ l ∈ Finset.Icc (pick i) j, ‖V l‖ ≤ Z) →
        ‖h.vectorRate j z v (V j) c‖ ≤ F*h.fixedCost hj (hp i) z v V c η Z) :
    ∃ G : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ G z) ∧
      Cost μ G ((Fintype.card I:ℝ)*(F*wholePrice (direction (reverseVelocity a w.2.1.2.1 X)) A D ((Q^3)^14*n₀) n₀ η (μ.real univ) d)) ∧
      ∀ᵐ z ∂μ, ‖h.vectorRate j z (direction (reverseVelocity a w.2.1.2.1 X)) (Shot.combined h (direction (reverseVelocity a w.2.1.2.1 X)) U z j) c‖^2 ≤ G z := by
  refine h.envelope_bill hj ha hA hw hx hv hU hμ pick hp ht hd hm hs c (fun _ => norm_nonneg _) ?_
  filter_upwards [hc] with z hzc
  obtain ⟨i,hi⟩ := hzc
  intro Z hfv hz
  refine ⟨i,(hi _ _ Z (hfv i) (fun l hl => hz l (Finset.mem_Icc.mp hl).2)).trans (mul_le_mul_of_nonneg_left ?_ hf)⟩
  exact h.fixed_le_near hj (hp i) _ _ _ _ _ (by rw [dist_self]; exact Real.sqrt_nonneg _)

end Room


end Gauge
end Critical.Shield.Method.Vary
