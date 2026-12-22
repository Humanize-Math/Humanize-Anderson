import Critical.TangentThermalGauge
import Critical.TangentFlowScaleMesh


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance tangentThermalVariationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Physical (bowl diff matrix)
open TwoLoop.Return.Difference.Fourth (remainder)
open TwoLoop.Return.Difference.Fourth.Thermal (Estimate damp)
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

/-! Three measurements at each logarithmic radius. The scalar term
carries the inverse squared radius, the quadratic term is unscaled and
the fourth-order remainder carries the squared radius. -/
structure ThermalVariation (f : F) (s t C : ℝ) : Prop where
  positive : 0 ≤ C
  scalar : s * |f 0| ≤ C
  matrix : ‖project f‖ ≤ C
  fourth : Estimate t f (t*C)

namespace ThermalVariation
variable {r : ℝ}

theorem add (h : ThermalVariation f s t A) (p : ThermalVariation g s t B) (hs : 0 ≤ s) :
    ThermalVariation (f+g) s t (A+B) := by
  refine ⟨add_nonneg h.positive p.positive,?_,?_,?_⟩
  · rw [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) hs).trans
      ((mul_add _ _ _).le.trans (add_le_add h.scalar p.scalar))
  · rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add h.matrix p.matrix)
  rw [mul_add]
  exact h.fourth.add p.fourth

theorem shrink (h : ThermalVariation f A B C) (hs : s ≤ A) (ht : B ≤ t) :
    ThermalVariation f s t C :=
  ⟨h.positive,(mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans h.scalar,h.matrix,
    (h.fourth.later ht).weaken (mul_le_mul_of_nonneg_right ht h.positive)⟩

theorem weaken (h : ThermalVariation f A B C) (hp : C ≤ D) (hb : 0 ≤ B) :
    ThermalVariation f A B D :=
  ⟨h.positive.trans hp,h.scalar.trans hp,h.matrix.trans hp,
    h.fourth.weaken (mul_le_mul_of_nonneg_left hp hb)⟩

theorem integrate {V : ℝ → F} (hs : s ≤ t) (ha : 0 < A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hu : ∀ x ∈ Icc s t, ∀ k, HasDerivAt (fun y => U y k) (V x k) x)
    (hv : ∀ x ∈ Icc s t, ThermalVariation (V x) A B C) :
    ThermalVariation (U t-U s) A B ((t-s)*C) := by
  have hh := sub_nonneg.mpr hs
  refine ⟨mul_nonneg hh hc,?_,?_,⟨by positivity,?_⟩⟩
  · have hh := real_mvt (u:=fun x => U x 0) (v:=fun x => V x 0) (C:=C/A)
      hs (fun x hx => hu x hx 0) (fun x hx => by
        rw [Real.norm_eq_abs,le_div_iff₀ ha,mul_comm]
        exact (hv x hx).scalar)
    rw [Pi.sub_apply,← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hh ha.le).trans_eq ?_
    field_simp
    ring
  · rw [map_sub]
    exact (real_mvt (u:=fun x => project (U x)) (v:=fun x => project (V x)) hs
      (fun x hx => projected_deriv (hu x hx)) (fun x hx => (hv x hx).matrix)).trans_eq
        (mul_comm _ _)
  intro k
  rw [remainder_sub,← Real.norm_eq_abs]
  have hp := TwoLoop.Return.Difference.Fourth.Thermal.pos B k
  rw [← le_div_iff₀' hp]
  exact (real_mvt (u:=fun x => remainder (U x) k) (v:=fun x => remainder (V x) k)
    hs (fun x hx => remainder_deriv (hu x hx) k)
    (C:=B*C*(1+frequency k)^2/damp B k) (fun x hx => by
      rw [Real.norm_eq_abs,le_div_iff₀' hp]
      exact (hv x hx).fourth.test k)).trans_eq (by ring)

end ThermalVariation


theorem Variation.thermal (h : Variation f s t A) (ht : 0 ≤ t) : ThermalVariation f s t A :=
  ⟨h.positive, h.scalar, h.matrix, TwoLoop.Return.Difference.Fourth.Thermal.Estimate.heat h.fourth ht⟩

variable {r : ℝ} {Y : ℕ → ℝ → F} {tick : ℕ → ℝ} {i j : ℕ} {J : ℕ → ℝ}

theorem mesh_thermal (ha : 0 ≤ A) (hm : Monotone tick)
    (hi : r ∈ Set.Icc (tick i) (tick (i+1))) (hj : t ∈ Set.Icc (tick j) (tick (j+1)))
    (hs : r ≤ t) (hn : i ≤ j)
    (hf : ∀ l ∈ Set.Icc i j, ∀ b c : ℝ, b ≤ c →
      Set.Icc b c ⊆ Set.Icc (tick l) (tick (l+1)) →
      Set.Icc b c ⊆ Set.Icc r t → ThermalVariation (Y l c-Y l b) A B ((c-b)*C))
    (hc : ∀ l ∈ Set.Ico i j,
      ThermalVariation (Y (l+1) (tick (l+1)) - Y l (tick (l+1))) A B (J l*C)) :
    ThermalVariation (Y j t - Y i r) A B (fare J i j r t*C) := by
  induction j, hn using Nat.le_induction generalizing t with
  | base =>
    have hu := hf _ ⟨le_rfl,le_rfl⟩ _ _ hs (Set.Icc_subset_Icc hi.1 hj.2) Set.Subset.rfl
    simpa only [fare,Finset.Ico_self,Finset.sum_empty,zero_add,add_zero] using hu
  | succ j h ih =>
    have hr := hi.2.trans (hm (Nat.succ_le_succ h))
    have he := hc j ⟨h,lt_add_one _⟩
    have hu := ih (Set.right_mem_Icc.mpr (hm (Nat.le_succ j))) hr
      (fun l hl b c hbc hlc hv => hf l ⟨hl.1,hl.2.trans (Nat.le_succ _)⟩ b c hbc hlc
        (hv.trans (Set.Icc_subset_Icc le_rfl hj.1)))
      (fun l hl => hc l ⟨hl.1,hl.2.trans (Nat.lt_succ_self _)⟩)
    have hv := hf (j+1) ⟨h.trans (Nat.le_succ _),le_rfl⟩ _ _ hj.1
      (Set.Icc_subset_Icc le_rfl hj.2) (Set.Icc_subset_Icc hr le_rfl)
    rw [fare_step h _ _ (tick (j+1)),add_mul,add_mul]
    have hh := (hu.add he ha).add hv ha
    rw [show Y j (tick (j+1)) - Y i r + (Y (j+1) (tick (j+1)) - Y j (tick (j+1))) +
      (Y (j+1) t - Y (j+1) (tick (j+1))) = Y (j+1) t - Y i r by abel] at hh
    exact hh


end Critical.Tangent.Cubic




