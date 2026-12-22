import PaperAlignment.EarlierNearPair

/-! Two-sample motion comparison, summing over the entire torus with no cell-count loss. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance iEarlierNearCompareMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance iEarlierNearCompareBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}



variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}


variable {D m₀ : ℝ} {p : Atom} {v u : Directions n} {z' : ℕ → Ω}


theorem motion_contrast (hd : d ≠ 0) (hG : 0 ≤ G)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 < κ) (hc : D ≤ κ*(m₀/2))
    (b : Seed.Cover r) (z z' : α → (ℕ → Ω)) (u v : α → Directions n)
    (hh : ∀ᵐ w ∂ρ, h.LocalJump n k (z w) a κ r G ∧ h.LocalJump n k (z' w) a κ r G)
    (ht : ∀ᵐ w ∂ρ, ∀ t : Directions n, ‖Reading.jump a (z w) (h.jointRate (coord n) k (z w) t) p -
      Reading.jump a (z' w) (h.jointRate (coord n) k (z' w) t) p‖ ≤ G * ‖t‖ * Real.exp (-D))
    (he : ∀ᵐ w ∂ρ, ∀ i, dist (b.center i) p.1 ≤ m₀*r/2 →
      crudeCell b i (u w) = crudeCell b i (v w))
    (hu : ∀ i, Capped ρ d (fun w => crudeCell b i (u w)) Y)
    (hv : ∀ i, Capped ρ d (fun w => crudeCell b i (v w)) Y) :
    Capped ρ d (fun w => Reading.jump a (z w) (h.jointRate (coord n) k (z w) (u w)) p -
      Reading.jump a (z' w) (h.jointRate (coord n) k (z' w) (v w)) p)
      ((G*Real.exp (-(D/2))) * (packing (κ/2) * (Y+Y))) := by
  classical
  let c (i : Fin b.n) := Real.exp (-(κ/2)*(dist (b.center i) p.1/r))
  have hc' (i) : 0 ≤ c i := (Real.exp_pos _).le
  have hb (i) : ∃ f : α → ℝ, Bound ρ d f (Y+Y) ∧
      ∀ᵐ w ∂ρ, ‖crudeCell b i (u w)‖+‖crudeCell b i (v w)‖ ≤ f w := by
    obtain ⟨f,hf,hf'⟩ := hu i
    obtain ⟨g,hg,hg'⟩ := hv i
    exact ⟨_,hf.add hg hd, (hf'.and hg').mono fun _ ht => add_le_add ht.1 ht.2⟩
  choose f hf hmaj using hb
  have hf' (i) : Bound ρ d (fun w => c i * f i w) (c i * (Y+Y)) := by
    simpa only [Real.norm_of_nonneg (hc' i)] using (hf i).scale (c i)
  let F := G*Real.exp (-(D/2))
  have hF : 0 ≤ F := by unfold F; positivity
  have hs := (Bound.sum (C:=fun i => c i * (Y+Y)) (T:=fun i w => c i * f i w)
    hd Finset.univ (fun i _ => hf' i)).scale F
  rw [Real.norm_of_nonneg hF,← Finset.sum_mul] at hs
  refine ⟨_,hs.mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (crudeCell_weight b hr hr' (by positivity : 0 < κ/2) p.1) (hf (b.label p.1)).pos) hF),?_⟩
  filter_upwards [hh,ht,he,ae_all_iff.mpr hmaj] with w hw ht' he' hm
  rw [motion_split b h k (z w),motion_split b h k (z' w),← Finset.sum_sub_distrib,
    smul_eq_mul,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  exact (motion_gradient_change hG hr hk.le hc hw.1 hw.2 ht' _
    (motion_supported hr b i (u w)) (motion_supported hr b i (v w)) (he' i)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm i) (hc' i)) hF)

end Room
end Gauge
end Critical.Shield.Method.Vary