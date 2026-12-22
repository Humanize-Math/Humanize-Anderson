import Critical.ContactSeedNoise

/-! Vanishing of the Gaussian cumulant leaves at least one
quadratic slot. The corresponding extra coupling is uniform in
the endpoints. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

def seedPrice (n : ℕ) (A D : ℝ) :=
  (Fintype.card (Fin n → Bool) : ℝ) * (cumulantWeightSum (Fin n) * (D*(A+D)^(n-1)))

theorem seedPrice_nonneg {A : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    0 ≤ seedPrice n A D := by
  have := cumulantWeightSum_nonneg (Fin n)
  unfold seedPrice
  positivity

theorem seed_price {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {A r g : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hr : 0 < r) (hg : 0 < g) (hu : g ≤ 1) (hn : 3 ≤ n)
    (X Y : Fin n → Z → ℂ) (a : Fin n → ℂ) (hx : ∀ i, Measurable (X i))
    (hy : ∀ i, Measurable (Y i)) (hx' : ∀ i, MemLp (X i) n μ)
    (hh : uvOrderedCumulant μ Y = 0)
    (hb : ∀ i, eLpNorm (Y i) n μ ≤ ENNReal.ofReal (A*r⁻¹^6*g))
    (he : ∀ i, eLpNorm (fun z => X i z-a i-Y i z) n μ ≤ ENNReal.ofReal (D*r⁻¹^6*g^2)) :
    ‖uvOrderedCumulant μ X‖ ≤ seedPrice n A D*g^(n+1)/r^(6*n) := by
  have hd : D*r⁻¹^6*g^2 ≤ (A+D)*r⁻¹^6*g :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))
      (by rw [sq]; exact mul_le_of_le_one_right hg.le hu) (sq_nonneg _) (by positivity)
  have hc : A*r⁻¹^6*g ≤ (A+D)*r⁻¹^6*g :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hD) (by positivity)) hg.le
  have h := norm_uvOrderedCumulant_sub_le_of_shifted_slotLpError (P := μ) X Y a
    (by rw [Fintype.card_fin]; omega) hx hy (by simpa only [Fintype.card_fin] using hx')
    (by positivity) hd (fun i => by rw [Fintype.card_fin]; exact (hb i).trans (ENNReal.ofReal_le_ofReal hc))
    (by simpa only [Fintype.card_fin] using he)
  rw [hh,sub_zero,Fintype.card_fin] at h
  refine h.trans_eq ?_
  unfold seedPrice
  suffices hh : ∀ a b : Fintype (Fin n → Bool),
      (@Fintype.card (Fin n → Bool) a : ℝ) *
        (cumulantWeightSum (Fin n)*(D*r⁻¹^6*g^2*((A+D)*r⁻¹^6*g)^(n-1))) =
      (@Fintype.card (Fin n → Bool) b : ℝ) *
        (cumulantWeightSum (Fin n)*(D*(A+D)^(n-1)))*g^(n+1)/r^(6*n) by
    exact hh _ _
  intro a b
  rw [Subsingleton.elim a b]
  rw [mul_pow,mul_pow,← pow_mul,div_eq_mul_inv,← inv_pow,
    show g^(n+1) = g^2*g^(n-1) by rw [← pow_add]; congr 1; omega,
    show r⁻¹^(6*n) = r⁻¹^6*r⁻¹^(6*(n-1)) by rw [← pow_add]; congr 1; omega]
  ring!

end Critical.Shield.Alarm.OffBall.Source.Boot
