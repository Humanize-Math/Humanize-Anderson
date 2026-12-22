import Critical.SpatialRestartWeighted

noncomputable section
namespace Critical.Tangent.Even.Pieces
open MeasureTheory Set
open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance spatialRestartTwoUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ρ a b c e g r u : ℝ} {Y Z : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem Allowance.pulse (h : Allowance W ρ 128 Y a b r e) (hZ : Bound ν₀ 128 Z g)
    (hc : 0 ≤ c) (hu : 0 ≤ u) :
    Allowance W ρ 128 (fun z => c*‖Y z‖ + u*‖Z z‖)
      (c*a) (c*b) (c*r) (c*e + u*g) := by
  obtain ⟨F,Q,hF,hQ,hb⟩ := h
  have hh := (hQ.norm.scale c).add (hZ.norm.scale u) (by decide)
  rw [Real.norm_of_nonneg hc,Real.norm_of_nonneg hu] at hh
  refine ⟨_,_,hF.norm.scale hc,hh,?_⟩
  filter_upwards [hb] with z hz
  simp only [smul_eq_mul,Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _)),
    Real.norm_of_nonneg (add_nonneg (mul_nonneg hc (norm_nonneg _)) (mul_nonneg hu (norm_nonneg _)))]
  rw [←add_assoc,←mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hz hc) le_rfl

theorem Allowance.joinTwo (h : Allowance W ρ 128 Y a b 0 e)
    (hz : Allowance W ρ 128 Z a b 0 e) :
    Allowance W ρ 128 (fun z => ‖Y z‖+‖Z z‖) (2*a) (2*b) 0 (2*e) := by
  obtain ⟨F,Q,hF,hQ,h₁⟩ := h
  obtain ⟨G,T,hG,hT,h₂⟩ := hz
  have hh : RawMajor W ρ 128 (fun z => ‖F z‖+‖G z‖) (2*a) (2*b) 0 := by
    have hu := RawMajor.merge (a:=a) (b:=b) (r:=0) (u:=1) (v:=1) (W:=W)
      (F:=fun z => ‖F z‖) (G:=fun z => ‖G z‖) (ρ:=ρ) (p:=128)
      (by simpa only [one_mul] using hF.norm) (by decide)
      (by simpa only [one_mul] using hG.norm) zero_le_one zero_le_one
    norm_num at hu
    exact hu
  rw [two_mul e]
  refine ⟨_,_,hh,hQ.norm.add hT.norm (by decide),?_⟩
  filter_upwards [h₁,h₂] with z hx hy
  simp only [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (add_le_add hx hy).trans_eq (by ring)
end Critical.Tangent.Even.Pieces
