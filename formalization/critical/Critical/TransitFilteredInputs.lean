import Critical.TransitFilteredPrice
import Critical.TransitFilteredFront
import Critical.TransitSparseUnwind

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredInputsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
local notation "k₀" => junction s x y
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "C₀" => (ratio A/Contact.S (a₀))

/-- Contribution from all updates whose own smoothing time exceeds the
earlier probe time. -/
def suffix (z : ℕ → Ω) (f : UnitTorusL2) :=
  smooth (a₀) (b₀) z f - ((a₀).b.V z - s.potentialAt k₀ w z) ((a₀).G z f)

/-- Only early updates of radius comparable to the measurement radius
or at most a polynomial multiple of it remain in this term. -/
def fragment (z : ℕ → Ω) (f : UnitTorusL2) :=
  (s.potentialAt k₀ w z - (b₀).b.V z) ((a₀).G z f)

theorem split_pull (z : ℕ → Ω) (f : UnitTorusL2) :
    pull (a₀) (b₀) z f = suffix p r h z f - fragment p r h z f := by
  simp only [pull_eq,suffix,fragment,ContinuousLinearMap.sub_apply]
  abel

theorem prepared (ha : Threshold q 0 (5*A/4)) (ha' : 40000 ≤ A)
    (hx : -A/88 ≤ x) (hx' : x ≤ -A/90) (hy : -A/100 ≤ y) (hy' : y ≤ 0)
    (z : ℕ → Ω) (u : UnitTorus) :
    let e := physicalHeatVector (L := 1) (warm_pos (a₀).positive) u
    Prefilter (warm_pos (b₀).positive) (ceiling A) (leakage n₀) (suffix p r h z e) ∧
    Prefilter (warm_pos (b₀).positive) (ceiling A) (leakage n₀)
      (smooth (a₀) (b₀) z e) := by
  intro e
  have hi : i₀ ≤ j₀ := p.face_le (by linarith only [s.pos,hx',hy])
  obtain ⟨ht,hl,hC⟩ := smooth_budget p r h ha (by linarith) hx hx' hy hy'
  obtain ⟨hu,he⟩ := suffix_price p r h ha ha' hx hx' hy hy' (junction_lower s hi)
  have hg : ‖(a₀).G z e‖ ≤ columnSize (a₀) (C₀) := by
    have hh := heat_preimage (hτ:=warm_pos (b₀).positive) (warm_pos (a₀).positive) hl u (hC hl u)
    have hf := hh.norm_input
    rw [add_zero] at hf
    exact (((a₀).G z).le_opNorm _).trans (mul_le_mul ((a₀).solve z).choose_spec.2 hf
      (norm_nonneg _) (div_nonneg (a₀).positive.le (a₀).pos.le))
  have hs := prepare (a₀) (b₀) z hl u (hC hl u)
  have hw := warm_suffix p r h hi z _ hg
  refine ⟨(hs.sub hw).mono (le_trans (le_of_eq ?_) hu) (by rwa [zero_add]),?_⟩
  · unfold prepSize
    ring
  refine hs.mono (le_trans ?_ hu) (Real.exp_pos _).le
  unfold prepSize
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (price_nonneg _ _ _) le_rfl) ht.positive.2.1)

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
