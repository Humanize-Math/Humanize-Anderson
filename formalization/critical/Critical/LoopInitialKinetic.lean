import Critical.LoopKineticUniform

/-! Simultaneous initial derivatives with respect to the logarithmic
cutoff and to the kinetic matrix, using one uniform constant. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

open Modes

theorem InitialSeries.mono {m : UnitTorusMollifier} {ε ℓ D C C' : ℝ} {Q : KineticMatrix}
    (h : InitialSeries m ε ℓ Q D C) (he : 0 < ε) (hl : 1 ≤ ℓ) (hc : C ≤ C') :
    InitialSeries m ε ℓ Q D C' :=
  ⟨h.mass,h.variance,h.massJet,h.varianceJet,h.massDeriv,h.varianceDeriv,
   h.I.trans (div_le_div_of_nonneg_right hc (sq_nonneg _)),
   h.I'.trans (div_le_div_of_nonneg_right hc (sq_nonneg _)),
   h.B.trans (mul_le_mul_of_nonneg_right hc (add_nonneg zero_le_one (Real.log_nonneg hl))),
   h.B'.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

structure KineticSeries (m : UnitTorusMollifier) (ε ℓ : ℝ) (Q H : KineticMatrix)
    (D C R : ℝ) : Prop where
  massSum : HasSum (Kinetic.firstTerm m ε ((ε*ℓ)^2) Q H) (Kinetic.mass m ε ((ε*ℓ)^2) Q H)
  varianceSum : HasSum (Kinetic.secondTerm m ε ((ε*ℓ)^2) Q H) (Kinetic.variance m ε ((ε*ℓ)^2) Q H)
  massDeriv : HasDerivAt (fun t : ℝ => sumI m ε ((ε*ℓ)^2) (Q+t • H))
    (Kinetic.mass m ε ((ε*ℓ)^2) Q H) 0
  varianceDeriv : HasDerivAt (fun t : ℝ => sumZ m ε ((ε*ℓ)^2) (Q+t • H))
    (Kinetic.variance m ε ((ε*ℓ)^2) Q H) 0
  I : |Kinetic.mass m ε ((ε*ℓ)^2) Q H| ≤ C*R/ε^2
  B : |Kinetic.variance m ε ((ε*ℓ)^2) Q H| ≤ C*R*(1+Real.log ℓ)
  trace : |Kinetic.variance m ε ((ε*ℓ)^2) Q H + D/2 * H.trace * Real.log ℓ| ≤ C*R

structure InitialData (m : UnitTorusMollifier) (ε ℓ : ℝ) (Q : KineticMatrix) (D C : ℝ) : Prop
    extends InitialSeries m ε ℓ Q D C where
  kinetic : ∀ {H : KineticMatrix} {R : ℝ}, 0 ≤ R → (∀ i j, |H i j| ≤ R) →
    KineticSeries m ε ℓ Q H D C R

theorem initial_data_unit :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ {L ℓ D : ℝ} {Q G : KineticMatrix},
      N ≤ L → 1 ≤ ℓ → ℓ^6 ≤ Real.sqrt N →
      matrixCube Q (2/Real.sqrt N) → matrixCube G (2/Real.sqrt N) →
      0 < D → D ≤ 1 → D * Real.sqrt G.det = d₀ → InitialData m L⁻¹ ℓ Q D C := by
  obtain ⟨A,hA,h⟩ := initial_series_unit m
  obtain ⟨B,hB,hv⟩ := Kinetic.variance_estimate m
  refine ⟨16*A+B,by positivity,?_⟩
  filter_upwards [h,hv,eventually_ge_atTop (4096:ℝ)] with N ha hb hn
  intro L ℓ D Q G hL ht he hQ hG hD h₁ h₂
  have hl : 0 < L := by linarith only [hn,hL]
  have hw := zero_lt_one.trans_le ht
  have hs : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have hq : 2/Real.sqrt N ≤ 1/16 :=
    (div_le_iff₀ (by linarith only [hs])).mpr (by linarith only [hs])
  have hQ' : matrixCube Q (1/16) := fun i j => (hQ i j).trans hq
  have hz : matrixCube 1 (2/Real.sqrt N) := fun i j => by
    rw [sub_self,abs_zero]
    positivity
  have h' := ha hL ht he hQ hG hD h₁ h₂
  have hu := ha hL ht he hz hG hD h₁ h₂
  refine ⟨h'.mono (by positivity) ht (by linarith only [hA,hB]),?_⟩
  intro H R hr hH
  have hp : 0 < (L⁻¹*ℓ)^2 := by positivity
  have hd := Kinetic.kinetic_derivatives m hp hQ' hr hH hu.mass.summable
    hu.variance.summable h'.mass.summable h'.variance.summable
  obtain ⟨hm,hm'⟩ := Kinetic.first_sum m hp (Kinetic.cube hQ') hr hH h'.mass.summable
  obtain ⟨hj,hj'⟩ := Kinetic.second_sum m hp (Kinetic.cube hQ') hr hH h'.variance.summable
  refine ⟨hm,hj,hd.1,hd.2,?_,?_,(hb hL ht he hQ hG hD h₁ h₂ hr hH).trans ?_⟩
  · refine hm'.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans h'.I)
      (by positivity : 0 ≤ 8*R)).trans ?_)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg hA.le hr,mul_nonneg hB.le hr])
      (sq_nonneg _)
  · refine hj'.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans h'.B)
      (by positivity : 0 ≤ 16*R)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [mul_nonneg hB.le hr])
      (add_nonneg zero_le_one (Real.log_nonneg ht))
  exact mul_le_mul_of_nonneg_right (by linarith only [hA]) hr

theorem initial_data :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ {M ℓ D : ℝ} {Q G : KineticMatrix},
      N ≤ M → 1 ≤ ℓ → ℓ^6 ≤ Real.sqrt N →
      matrixCube Q (2/Real.sqrt N) → matrixCube G (2/Real.sqrt N) →
      0 < D → D ≤ 1 → D * Real.sqrt G.det = d₀ →
      InitialData m (Real.exp (-M)) ℓ Q D C := by
  obtain ⟨C,hC,h⟩ := initial_data_unit m
  refine ⟨C,hC,h.mono ?_⟩
  intro N hn M ℓ D Q G hm
  rw [Real.exp_neg]
  exact hn (show N ≤ Real.exp M by linarith only [hm,Real.add_one_le_exp M])

end Critical.TwoLoop.Return
