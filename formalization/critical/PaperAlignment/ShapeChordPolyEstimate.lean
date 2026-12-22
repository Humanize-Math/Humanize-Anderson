import PaperAlignment.ShapeChordPolyPrice

/-! Initial Wick derivative for the full, unprojected physical cubic
field. Both endpoints use the same seven fixed samples. The deterministic
mass is adjusted affinely and the heat time is kept fixed. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

open TwoLoop.Return TwoLoop.Return.FinitePart
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem physical_rates :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ ℓ in atTop, ∀ {L : ℝ}, ℓ^2 ≤ L →
      ∀ {Q : Entries} (hQ : matrixCube (Matrix.of Q) (1/8)), matrixCube (Matrix.of Q) (1/ℓ^3) →
      ∀ {i : Cutoff}, i.ε = L⁻¹ → ∀ {τ g c a : ℝ}, τ = (L⁻¹*ℓ)^2 →
      (∀ s ∈ Icc (0:ℝ) 1, |τ*(c+s*a-1)| ≤ g^2*ℓ^23) → g^2*ℓ^48 ≤ 1 →
      let V := variance φ ψ W i hQ τ g c a
      let M := mass φ ψ W i hQ τ g c a
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt M (rate M t) (Icc 0 1) t ∧
        HasDerivWithinAt V (rate V t) (Icc 0 1) t ∧
        |rate V t - ((g^2)^2*Mixing.finiteSpeed φ ψ origin t +
          4*Tangent.Origin.zeroWeight τ*g^2*rate M t)| ≤ D*(g^2)^2/ℓ^2 := by
  obtain ⟨K,hK,hk⟩ := bounded
  obtain ⟨C,hC,hc⟩ := Mixing.grid_origin_error φ ψ
  obtain ⟨_,_,hd⟩ := Mixing.shapeB φ ψ
  refine ⟨38*K+C,by positivity,?_⟩
  have hh := eventually_all.mpr (fun j => paid (Mixing.along φ ψ (point j)) W)
  filter_upwards [hh,hc,hd,eventually_ge_atTop (1:ℝ)]
    with ℓ hp he hf hl L hL Q hQ hu i hi τ g c a ht hm hg V M t h₀
  have hℓ := zero_lt_one.trans_le hl
  have hL' := (show 0 < ℓ^2 by positivity).trans_le hL
  have ht' : 0 < τ := by rw [ht]; positivity
  have hi' := fun x (hx : x ∈ Icc (0:ℝ) 1) => interpolate φ ψ W i hQ τ g c a ht' hx
  refine ⟨within (fun x hx => (hi' x hx).1) h₀,within (fun x hx => (hi' x hx).2) h₀,?_⟩
  obtain ⟨_,hb,_⟩ := hf L hL Q hu
  let Z := Mixing.physical φ ψ L ℓ Q
  have hz : rate Z t = Mixing.gridSpeed φ ψ L ℓ (Matrix.of Q) t :=
    grid_rate φ ψ (fun x hx => (hb x hx).1) h₀ (hb t h₀).2.1
  have h₁ : |rate V t - ((g^2)^2*rate Z t +
      4*Tangent.Origin.zeroWeight τ*g^2*rate M t)| ≤ K*(38*(g^2)^2/ℓ^2) := by
    refine rate_bound (d:=g^2) (hk t h₀) (by positivity) ?_
    intro j
    have hh := (hb _ (point_range j)).1
    unfold Mixing.physical at hh
    unfold Z Mixing.physical
    rw [← ht] at hh ⊢
    exact hp j hL hQ hi ht hh (hm _ (point_range j)) hg
  rw [hz] at h₁
  have h₂ := (he L hL Q hu).2 t h₀
  have h₃ : |(g^2)^2*Mixing.gridSpeed φ ψ L ℓ (Matrix.of Q) t +
      4*Tangent.Origin.zeroWeight τ*g^2*rate M t - ((g^2)^2*Mixing.finiteSpeed φ ψ origin t +
        4*Tangent.Origin.zeroWeight τ*g^2*rate M t)| ≤ (g^2)^2*(C/ℓ^2) := by
    rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))

end Critical.Shield.Method.Vary.ShapeGauges.Six
end