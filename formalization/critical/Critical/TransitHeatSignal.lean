import Critical.TransitHeatVector

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatSignalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- The mask derivative is controlled uniformly on a local patch.
Different points of the patch can select different starting faces. -/
theorem mask_choice {I : Type} [Fintype I] (pick : I → ℕ) (hp : ∀ i, pick i < j)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
    (c : UnitTorus) {η F Z : ℝ} (hf : 0 ≤ F)
    (hc : ∀ y, dist y c ≤ Real.sqrt t₀ → ∃ i,
      ‖h.vectorRate j z v (V j) y‖ ≤ F*h.fixedCost hj (hp i) z v V y η Z) :
    ∃ i, |h.maskRate j z v (V j) c| ≤
      (responseGain m*F)*h.nearCost hj (hp i) z v V c η Z := by
  let G (i : I) := F*h.nearCost hj (hp i) z v V c η Z
  obtain ⟨i,_⟩ := hc c (by rw [dist_self]; exact Real.sqrt_nonneg _)
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.univ : Finset I) G
    ⟨i,Finset.mem_univ _⟩
  have he (y) (hy : dist y c ≤ Real.sqrt t₀) :
      ‖h.vectorRate j z v (V j) y‖ ≤ G k := by
    obtain ⟨l,hl⟩ := hc y hy
    exact hl.trans ((mul_le_mul_of_nonneg_left
      (h.fixed_le_near hj (hp l) z v V η Z hy) hf).trans (hk l (Finset.mem_univ _)))
  have hn := (norm_nonneg _).trans (he c (by rw [dist_self]; exact Real.sqrt_nonneg _))
  refine ⟨k,?_⟩
  rw [mul_assoc]
  exact h.local_sensor z v (V j) hn c he

theorem signal_bill (ha : s.Account Q) (hA : 8*(2+1+B+1)+2 ≤ A)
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
    (hc : ∀ᵐ z ∂μ, ∀ y, dist y c ≤ Real.sqrt t₀ → ∃ i, ∀ (v : Input) (V : ℕ → UnitTorusOperator) (Z : ℝ),
        h.Follows z v V (pick i) j → (∀ l ∈ Finset.Icc (pick i) j, ‖V l‖ ≤ Z) →
        ‖h.vectorRate j z v (V j) y‖ ≤ F*h.fixedCost hj (hp i) z v V y η Z) :
    ∃ G : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ G z) ∧
      Cost μ G ((Fintype.card I:ℝ)*((responseGain m*F)*wholePrice (direction (reverseVelocity a w.2.1.2.1 X)) A D ((Q^3)^14*n₀) n₀ η (μ.real univ) d)) ∧
      ∀ᵐ z ∂μ, |Shot.signal h (direction (reverseVelocity a w.2.1.2.1 X)) U j z c|^2 ≤ G z := by
  refine h.envelope_bill hj ha hA hw hx hv hU hμ pick hp ht hd hm hs c (fun _ => abs_nonneg _) ?_
  filter_upwards [hc] with z hzc
  intro Z hfv hz
  let v := (direction (reverseVelocity a w.2.1.2.1 X))
  refine h.mask_choice hj pick hp z v (Shot.combined h v U z) c hf ?_
  intro y hy
  obtain ⟨i,hi⟩ := hzc y hy
  exact ⟨i,hi _ _ Z (hfv i) (fun l hl => hz l (Finset.mem_Icc.mp hl).2)⟩

end Room


end Gauge
end Critical.Shield.Method.Vary
