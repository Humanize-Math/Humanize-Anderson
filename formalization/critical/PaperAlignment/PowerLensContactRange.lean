import PaperAlignment.PowerLensContactCover

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Set Filter Metric
open Critical.Tangent.Cylindrical Channel Local
open Critical.Seed Critical.Shield.Alarm.Mass
open scoped NNReal FixedMass InnerProductSpace
local instance ulLensContactRange : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {n : ℕ} {r κ : ℝ} (b : Seed.Cover r) (j : Fin b.n)
local notation "μ" => (volume : Measure UnitTorus)


open Critical.Tangent.FreeSum


open Critical.Tangent.Even
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {Y t : ℝ} {p : ℕ}

theorem contact_unmask {V : Type} [NormedAddCommGroup V] {Z : Ω → V} {S : Set Ω}
    (hS : MeasurableSet S) (h : Bound ν p (S.indicator Z) Y) :
    Bound (ν.restrict S) p Z Y := by
  refine ⟨h.pos,(h.measured.mono_measure Measure.restrict_le_self).congr ?_,?_⟩
  · filter_upwards [ae_restrict_mem hS] with z hz
    exact indicator_of_mem hz Z
  · rw [←eLpNorm_indicator_eq_eLpNorm_restrict hS]
    exact h.upper

theorem contact_factor {A : ℝ} {a v : ℕ} (hA : 49 ≤ A) (hr : 0 < r)
    (ht : 0 < t) (hu : t ≤ A^a*r) (hy : 0 ≤ Y) :
    ((2*(t/r+2)+1)^2 * ((A^(v+(2*a+1)))⁻¹*Y)) ≤ (A^v)⁻¹ * Y := by
  have ha : 1 ≤ A := by linarith
  have ha' : 0 < A := zero_lt_one.trans_le ha
  have hb : 2*(t/r+2)+1 ≤ 7*A^a := by
    linarith only [(div_le_iff₀ hr).mpr hu,one_le_pow₀ ha (n:=a)]
  have he : (2*(t/r+2)+1)^2 ≤ A^(2*a+1) := by
    refine (pow_le_pow_left₀ (by positivity) hb 2).trans ?_
    rw [mul_pow,pow_add,mul_comm 2 a,pow_mul,pow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hA]) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq ?_
  rw [pow_add A v]
  field_simp
  ring

include b in
theorem contact_masked_cover {A : ℝ} {a v : ℕ} {S : Set Ω} (hS : MeasurableSet S)
    (c : Cover t) (i : Fin c.n) (hA : 49 ≤ A) (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 < t)
    (hu : t ≤ A^a*r) (u : Ω → Directions n)
    (hb : ∀ j, Bound ν 128 (S.indicator (fun z => crudeCell b j (u z)))
      ((A^(v+(2*a+1)))⁻¹*Y)) :
    Bound (ν.restrict S) 128 (fun z => crudeCell c i (u z)) ((A^v)⁻¹*Y) := by
  have hc := fun j => contact_unmask hS (hb j)
  have hm : AEStronglyMeasurable u (ν.restrict S) := by
    have hh := Bound.uniform_sum (T:=fun j z => crudeCell b j (u z))
      (by decide : 128 ≠ 0) Finset.univ (fun j _ => hc j)
    exact hh.measured.congr (.of_forall fun z => crudeCell_sum b (u z))
  have ha : 0 < A := by linarith
  have hy : 0 ≤ Y := nonneg_of_mul_nonneg_right (hc (b.label (c.center i))).pos (by positivity)
  have hm' := lens_larger_cell b c i hr hr' ht u hm (by decide : 64 ≠ 0) hc
  exact hm'.mono (contact_factor hA hr ht hu hy)

end Critical.Shield.Method.Vary.Gauge.Room
end
