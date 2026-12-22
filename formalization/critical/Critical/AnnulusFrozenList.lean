import Critical.AnnulusFrozenConvex
import Critical.AnnulusFrozenTerm

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenListInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

variable {I : Type} {F G : Tape → ℝ} {u v : ℝ}

theorem RawMajor.zero (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (ρ : ℝ) (p : ℕ) : RawMajor W ρ p (fun _ => 0) 0 0 0 := by
  refine RawMajor.single (G := fun _ => 0) (x := 0)
    measurable_const measurable_const (fun _ _ _ => rfl) Bound.zero Bound.zero ?_
  simpa only [sub_zero] using (Bound.zero (μ := tapeLaw W) (p := p) (H := ℝ))

theorem RawMajor.merge (h : RawMajor W ρ p F (u*a) (u*b) (u*r)) (hp : p ≠ 0)
    (g : RawMajor W ρ p G (v*a) (v*b) (v*r)) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    RawMajor W ρ p (fun z => F z + G z) ((u+v)*a) ((u+v)*b) ((u+v)*r) := by
  rcases hu.eq_or_lt with he|hu
  · subst u
    simp only [zero_mul,zero_add] at h ⊢
    have hh := g.pad hp h.1 (h.bound hp)
    simp only [add_zero] at hh
    simpa only [add_comm (G _)] using hh
  rcases hv.eq_or_lt with he|hv
  · subst v
    simp only [zero_mul,add_zero] at g ⊢
    simpa only [add_zero] using h.pad hp g.1 (g.bound hp)
  have hc := add_pos hu hv
  have hh := h.scale (inv_pos.mpr hu).le
  have hg := g.scale (inv_pos.mpr hv).le
  simp only [inv_mul_cancel_left₀ hu.ne'] at hh
  simp only [inv_mul_cancel_left₀ hv.ne'] at hg
  have hq := (hh.convex hp hg (div_pos hu hc).le (div_pos hv hc).le
    (by rw [← add_div,div_self hc.ne'])).scale hc.le
  have he (z : Tape) : (u+v)*(u/(u+v)*(u⁻¹*F z)+v/(u+v)*(v⁻¹*G z)) = F z+G z := by
    field_simp
    ring
  simpa only [he] using hq

theorem weighted (hp : p ≠ 0) (s : Finset I) (w : I → ℝ) (Z : I → Tape → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hz : ∀ i ∈ s, RawMajor W ρ p (Z i) (w i*a) (w i*b) (w i*r)) :
    let c := ∑ i ∈ s, w i
    RawMajor W ρ p (fun z => ∑ i ∈ s, Z i z) (c*a) (c*b) (c*r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,zero_mul] using RawMajor.zero W ρ p
  | @insert i s hi ih =>
    have hv (j) (hj : j ∈ s) := hw j (Finset.mem_insert_of_mem hj)
    have ht := ih hv (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    have hh := (hz i (Finset.mem_insert_self i s)).merge hp ht (hw i (Finset.mem_insert_self i s))
      (Finset.sum_nonneg hv)
    simpa only [Finset.sum_insert hi] using hh

theorem envelope_sum {M : Type} [NormedAddCommGroup M]
    (hp : p ≠ 0) (s : Finset I) (w : I → ℝ) (V : I → (ℕ → Ω) → M)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hz : ∀ i ∈ s, ∃ Z : Tape → ℝ, RawMajor W ρ p Z (w i*a) (w i*b) (w i*r) ∧
      ∀ᵐ z ∂ν₀, ‖V i z‖ ≤ Z (project W z)) :
    let c := ∑ i ∈ s, w i
    ∃ Z : Tape → ℝ, RawMajor W ρ p Z (c*a) (c*b) (c*r) ∧
      ∀ᵐ z ∂ν₀, ‖∑ i ∈ s, V i z‖ ≤ Z (project W z) := by
  classical
  choose! Z h₁ h₂ using hz
  refine ⟨_,weighted hp s w Z hw h₁,?_⟩
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr h₂] with z hz
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hz)

end Pieces
end Critical.Tangent.Even
