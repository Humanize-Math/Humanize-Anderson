import PaperAlignment.FixedPairLimit
import PaperAlignment.FixedPairCenter
import Critical.MeterRegularWeights
import PaperAlignment.FixedAt

/-! Regularity under changes of both physical and measuring matrices,
and compatibility between charts in the same integer strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

local notation "Pair" => Input × State
local notation "j₀" => g.grid.firstFace (-N/100)
open Tangent
variable {x₁ : State}

variable (hmatrix : ∀ᶠ a : Pair in 𝓝 (w,x₀), Allows β a.1 a.2)
local notation "E₀" => h.safe j₀

def weightedSlope (v : Input) (a : Pair × ℝ) (z : ℕ → Ω) :=
  p.pairWeight a.1 z * p.pairSlope v 0 a z

variable {s : Gauge W φ m B M} (p' : s.Shot (-N/100)) (h' : s.Room w)
  (he : ⌊A⌋₊ = ⌊M⌋₊)

include h h' he in
theorem same_atMatrix (k : Grid 4) (x₀ : State) :
    p.atMatrix x₀ k w = p'.atMatrix x₀ k w := by
  rw [p.atMatrix_eq h,p'.atMatrix_eq h',p.same_contact h p' h' he]

include he in
theorem same_pairSlope (v : Input) (k : Grid 4) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hw' : ∀ᶠ u in 𝓝 w, s.Room u) :
    ∀ᶠ a in offsets (w,x₀), p.pairSlope v k a = p'.pairSlope v k a := by
  have hh : ∀ᶠ a : Pair in 𝓝 (w,x₀), g.Room a.1 ∧ s.Room a.1 :=
    (continuous_fst.tendsto (w,x₀)).eventually (hw.and hw')
  filter_upwards [offsets_base.eventually hh,(pair_move v).eventually hh] with a ha hd
  funext z
  by_cases h : Allows β a.1.1 a.1.2 ∧ Allows β (a.1.1 + a.2 • v) a.1.2
  · rw [pairSlope,pairSlope,if_pos (And.intro ha.1 (And.intro h.1 (And.intro hd.1 h.2))),
      if_pos (And.intro ha.2 (And.intro h.1 (And.intro hd.2 h.2))),testSecant,testSecant,
      p.same_atMatrix ha.1 p' ha.2 he k a.1.2,p.same_atMatrix hd.1 p' hd.2 he k a.1.2]
  rw [pairSlope,pairSlope,if_neg (fun H => h ⟨H.2.1,H.2.2.2⟩),
    if_neg (fun H => h ⟨H.2.1,H.2.2.2⟩)]

include he in
theorem same_weightedSlope (v : Input) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hw' : ∀ᶠ u in 𝓝 w, s.Room u) :
    ∀ᶠ a in offsets (w,x₀), p.weightedSlope v a = p'.weightedSlope v a := by
  have hh : ∀ᶠ a : Pair in 𝓝 (w,x₀), g.Room a.1 ∧ s.Room a.1 :=
    (continuous_fst.tendsto (w,x₀)).eventually (hw.and hw')
  filter_upwards [offsets_base.eventually hh,p.same_pairSlope p' he v 0 hw hw' (x₀:=x₀)]
    with a ha hd
  have hp : p.pairProbe a.1 = p'.pairProbe a.1 := by
    by_cases h : Allows β a.1.1 a.1.2
    · rw [pairProbe,pairProbe,if_pos (And.intro ha.1 h),if_pos (And.intro ha.2 h),
        p.same_atMatrix ha.1 p' ha.2 he 0 a.1.2]
    rw [pairProbe,pairProbe,if_neg (fun H => h H.2),if_neg (fun H => h H.2)]
  funext z
  rw [weightedSlope,weightedSlope,pairWeight,pairWeight,hp,hd]

include hmatrix in
theorem allows_slice : ∀ᶠ u in 𝓝 w, Allows β u x₀ :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hmatrix

include b hmatrix in
theorem measured_ref_field (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (k : Grid 4) (hk : lowProbe k) :
    Truncation.Measured ν₀ (p.pairSlope v k) (w,x₀) A (crudePrice m)
      (∫ z in (E₀), p.testActual h hx₀ v k z ∂ν₀) := by
  have hi := p.fixed_screen_square h b hx₀ (allows_slice hmatrix) ha hw hv hk (F:=fun _ => 1)
    measurable_const (fun _ => by rw [abs_one]; exact one_le_pow₀ b.account.one)
  simp only [one_mul] at hi
  exact ⟨E₀,p.testActual h hx₀ v k,⟨h.safe_meas p.bound,hs,hi.1,hi.2.1,hi.2.2,
    .of_forall fun a => (p.pairSlope_meas v k a).aestronglyMeasurable,
    p.pairSlope_limit h hx₀ hmatrix v k hw⟩,rfl⟩

include b hmatrix in
theorem measured_ref_mixed (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) :
    Truncation.Measured ν₀ (p.weightedSlope v) (w,x₀) A (crudePrice m)
      (∫ z in (E₀), p.atCentered x₀ w z * p.testActual h hx₀ v 0 z ∂ν₀) := by
  have hi := p.fixed_screen_square h b hx₀ (allows_slice hmatrix) ha hw hv (k:=0) (Or.inl rfl)
    (p.fixed_screen_centered_meas h hx₀) (p.fixed_screen_centered_bound h b hx₀ ha)
  refine ⟨E₀,fun z => p.atCentered x₀ w z * p.testActual h hx₀ v 0 z,
    ⟨h.safe_meas p.bound,hs,hi.1,hi.2.1,hi.2.2,.of_forall fun a => ?_,?_⟩,rfl⟩
  · exact ((p.pairWeight_meas a.1).mul (p.pairSlope_meas v 0 a)).aestronglyMeasurable
  intro a ha'
  have ht : Tendsto (fun n => (a n).1) atTop (𝓝 (w,x₀)) := offsets_base.comp ha'
  filter_upwards [ae_restrict_of_ae (p.pairWeight_limit h hx₀ hmatrix hw ht),
    p.pairSlope_limit h hx₀ hmatrix v 0 hw a ha'] with z hc hd
  exact hc.mul hd


end Shot
end Gauge
end Critical.Shield.Method.Vary
