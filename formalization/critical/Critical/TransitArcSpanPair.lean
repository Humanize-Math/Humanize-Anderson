import Critical.TransitArcSpanNear
import Critical.TransitArcLegOuterBase


noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Shield Shield.Alarm
open Shield.Alarm.OffBall.Collar Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {δ w B : ℝ} {G : KineticMatrix}


open LinearFlow.Meter Shield.Alarm.OffBall.Source
variable {H c : ℝ}

theorem span_pair (hd : 0 < δ) (hB : 0 ≤ B) (hH : 0 < H) (hc : 0 < c) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧
    ∀ {w t : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 → w^2 = t →
      ∀ (hr : 0 < t/512) {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact Ω δ), y.a = matrixHeat G hG → y.S = w^2 →
      y.b.ref.D = (matrixKinetic G hG).D →
      ∀ {a : Coordinates.Kinetic}, Secure y.b t a (t/δ) →
      (∀ ω, reaction y.b t a ω = y.G ω) →
      ∀ ω ν : Ω, Prepared (y.b.V ω) w B → Prepared (y.b.V ν) w B →
      ∀ {R : ℝ}, 0 ≤ R → ∀ {x : UnitTorus},
      FormError (y.b.A ω) (y.b.A ν) (w^2) (H*Real.exp (-(c*(R/16/w)))) (testing (R/16/4) x) →
      ∀ z, w^2*‖physicalHeatSmoothedKernel hr (y.G ω) (x,z) -
        physicalHeatSmoothedKernel hr (y.G ν) (x,z)‖ ≤ C*Real.exp (-b*(R/w)) := by
  obtain ⟨C,M,b,hC,hM,hb,hn⟩ := span_near (Ω:=Ω) hd hB
  obtain ⟨D,d,h⟩ := outer_base hd hB
  have hd' := h.pos
  have hd₀ := h.decay
  let k := min (min b c/16) (d/4096)
  refine ⟨C+M*H+2*D,k,by positivity,by unfold k; positivity,?_⟩
  intro w t hw hu hπ ht hr G hG y hy hs hD a ha he ω ν hω hν R hR x hf z
  subst t
  by_cases hz : dist x z ≤ R/16/256
  · have hen {j : ℝ} (hj : min b c ≤ j) :
        Real.exp (-(j*(R/16/w))) ≤ Real.exp (-k*(R/w)) := by
      have hk : k ≤ j/16 := (min_le_left _ _).trans (div_le_div_of_nonneg_right hj (by norm_num))
      apply Real.exp_le_exp.mpr
      rw [show -(j*(R/16/w)) = -(j/16)*(R/w) by ring]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hk) (div_nonneg hR hw.le)
    refine (hn hw hu hπ hr hG y hy hs ω ν hω hν hz (by positivity) hf).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (hen (min_le_left b c)) hC
    have h₂ := mul_le_mul_of_nonneg_left (hen (min_le_right b c)) (mul_nonneg hM hH.le)
    linarith only [h₁,h₂,mul_nonneg hd' (Real.exp_pos (-k*(R/w))).le]
  have he' : edge d w x z ≤ Real.exp (-k*(R/w)) := by
    have hk : k ≤ d/4096 := min_le_right _ _
    apply Real.exp_le_exp.mpr
    have hi : R/4096 ≤ dist x z := by linarith only [hz]
    rw [neg_mul,neg_mul]
    apply neg_le_neg
    refine (mul_le_mul_of_nonneg_right hk (div_nonneg hR hw.le)).trans ?_
    rw [show d/4096*(R/w) = d*(R/4096/w) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi hw.le) hd₀.le
  have he₁ (u : Ω) (hu' : Prepared (y.b.V u) w B) :
      ‖physicalHeatSmoothedKernel hr (y.G u) (x,z)‖ ≤ D/w^2*Real.exp (-k*(R/w)) := by
    rw [← he]
    exact (h.sample hw hu hπ rfl hG u hr hD (fun {_ _} hf => hu' hf) ha x z).trans
      (mul_le_mul_of_nonneg_left he' (by positivity))
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (he₁ _ hω) (he₁ _ hν))) (sq_nonneg _)).trans ?_
  rw [mul_add,← mul_assoc, show w^2*(D/w^2) = D by field_simp]
  linarith only [mul_nonneg (add_nonneg hC (mul_nonneg hM hH.le)) (Real.exp_pos (-k*(R/w))).le]

end Critical.Trajectory.FirstContact.Contact
