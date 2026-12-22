import Critical.OriginBeamFirst

noncomputable section
namespace Critical.Tangent.Origin
open PAM4D FixedMass MeasureTheory Modes TwoLoop.Return Trajectory.FirstContact.Outer
open scoped FixedMass
set_option maxHeartbeats 410000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
variable {Q : KineticMatrix} {ε ℓ g t M c : ℝ}

theorem Small.tiny (h : Small t g ℓ) {n : ℕ} (hn : n ≤ 18) : g^2*t^n ≤ 1/10000000000 := by
  refine (h.shrink (by omega : n+12 ≤ 30)).trans ?_
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (10000000000:ℝ) ≤ 16^12).trans
    (pow_le_pow_left₀ (by norm_num) h.big _))

theorem beam_size (he : 0 < ε) (hs : Small t g ℓ) (hu : 0 ≤ M) (hm : M ≤ (ε⁻¹)^4*t)
    (hc : |(ε*ℓ)^2*(c-1)| ≤ t^5*g^2) :
    beamWick (g^2) ((ε*ℓ)^2) c M ≤ (g/2000)^2 := by
  let d := (1:ℝ)/10000000000
  let r := (ε*ℓ)^2
  have ht := zero_lt_one.trans_le hs.unit
  have hp := zero_lt_one.trans_le hs.lower
  have hx : r^2*M ≤ t^9 := by
    refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
    have heq : r^2*((ε⁻¹)^4*t) = ℓ^4*t := by unfold r; field_simp; ring
    exact heq.trans_le ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.le hs.upper 4) ht.le).trans_eq (by ring))
  have hy : g^2*(r^2*M) ≤ d :=
    (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans (hs.tiny (by decide))
  have hz : |r*(c-1)| ≤ d :=
    hc.trans ((mul_comm _ _).trans_le (hs.tiny (by decide)))
  have hh : (r*(c-1))^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have ha := pow_le_pow_left₀ (by positivity) hy 2
  unfold beamWick
  rw [show (ε*ℓ)^2 = r from rfl,show g^2*(2*(g^2)^2*(15*r^4*M^2)+2*(4*(r*(c-1))^2)) +
    (g^2)^2*(2*r^2*M) = g^2*(30*(g^2*(r^2*M))^2+8*(r*(c-1))^2+2*(g^2*(r^2*M))) by ring]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 30))
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)))
    (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2))) (sq_nonneg g)).trans ?_
  unfold d
  linarith only [sq_nonneg g]

theorem Prices.cov (hp : Prices φ i.ε t) :
    Summable (covariance φ i.ε) ∧ (∑' j, covariance φ i.ε j) ≤ (i.ε⁻¹)^4*t := by
  obtain ⟨_,_,_,L,hL,h⟩ := hp
  obtain ⟨u,hu,h₀⟩ := h (i := i) (j := i) (h := 0) (by constructor <;> norm_num) (by simp) rfl
  have hs := Summable.of_nonneg_of_le (covariance_nn _ _) hu.first hu.regular
  have h₁ : L ≤ t := by
    have hl := hu.large
    have he := mul_le_mul (by linarith only [hl] : 1 ≤ 15*(2+L)) (le_self_pow₀ hl
      (by decide : (2:ℕ) ≠ 0)) (zero_le_one.trans hl) (by linarith only [hl])
    linarith only [he,hL]
  exact ⟨hs,(hasSum_le hu.first hs.hasSum hu.regular.hasSum).trans
    (h₀.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))⟩

end Critical.Tangent.Origin

