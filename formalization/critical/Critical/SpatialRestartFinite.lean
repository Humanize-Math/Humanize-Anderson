import Critical.SpatialRestartWeighted

noncomputable section
namespace Critical.Tangent.Even.Pieces
open MeasureTheory Set
open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance spatialRestartFiniteUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ρ a b c e g r u : ℝ} {Y Z : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


theorem Allowance.finite_window {I : Type} (t : Finset I) (V : I → (ℕ → Ω) → ℝ)
    (h : ∀ i ∈ t, Allowance W ρ 128 (V i) a b r e) :
    Allowance W ρ 128 (fun z => ∑ i ∈ t, ‖V i z‖)
      (t.card*a) (t.card*b) (t.card*r) (t.card*e) := by
  classical
  unfold Allowance at h
  choose! F Q hf hq hh using h
  have hw := weighted (W:=W) (ρ:=ρ) (a:=a) (b:=b) (r:=r)
    (by decide : (128:ℕ) ≠ 0) t (fun _ => 1) (fun i z => ‖F i z‖)
    (fun _ _ => zero_le_one) (fun i hi => by simpa only [one_mul] using (hf i hi).norm)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hw
  have hd := Bound.uniform_sum (T:=fun i z => ‖Q i z‖) (by decide : (128:ℕ) ≠ 0)
    t (fun i hi => (hq i hi).norm)
  refine ⟨_,_,hw,hd,?_⟩
  filter_upwards [(ae_ball_iff t.countable_toSet).mpr hh] with z hz
  simp only [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum hz

end Critical.Tangent.Even.Pieces
