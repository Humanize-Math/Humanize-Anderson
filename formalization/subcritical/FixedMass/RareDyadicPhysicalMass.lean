import FixedMass.RareComparableEarlierGap

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareDyadicPhysicalUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_eventually_rarePhysical_dyadic_mass_transfer {m δ A : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hA : 1 ≤ A) :
    ∃ R q : ℝ, 1 ≤ R ∧ 1/2 ≤ q ∧ q < 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (W : ℕ → ScreeningPotentialSection Ω)
        (ω : ℕ → Ω) (L : ℕ → ℝ) (hL₀ : ∀ n, 0 < L n) (v : ℕ → UnitTorusDomain) (f : ℕ → UnitTorusL2)
        {s B D : ℝ} (hs : 0 < s) (hB : 0 ≤ B) (hD : 0 ≤ D),
      let r (k n : ℕ) := (s*(1/2:ℝ)^k)/(L n)
      (∀ n, ‖(v n : UnitTorusL2)‖ ≤ B) →
      (∀ᶠ n in atTop, ‖f n‖ ≤ (L n)^2*D) →
      (∀ᶠ n in atTop, boundedPerturbedDomainOperator m (-((W n).operator (ω n))) (v n) = f n) →
      (∀ k, ∀ᶠ n in atTop,
        ∃ (ρ : ℝ) (hρ : 0 < ρ) (U : ScreeningPotentialSection Ω),
          R*r (k+1) n ≤ ρ ∧ ρ ≤ A*R*r (k+1) n ∧ ρ ≤ 1 ∧ 2*Real.pi*ρ ≤ 1 ∧
          (∀ x, (W n).value (ω n,x) ≤ U.value (ω n,x)) ∧ physicalScreeningGapAt m hm hρ δ (U.operator (ω n))) →
      ∃ M ≥ 0, ∀ k, ∀ᶠ n in atTop, ∀ z : UnitTorus,
        torusLocalMass (unitGaugeCube z (r k n) 1) (v n : UnitTorusL2) ≤ M*q^k := by
  obtain ⟨R,c,hR,hc,hGap⟩ := exists_local_bare_gap_of_comparable_earlier_radius hm hδ hA
  obtain ⟨J,hJ,hStep⟩ := exists_physical_local_gauge_mass_step
  let a := 4*J^2
  let b := c/2 + a
  let θ := a/b
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 < b := add_pos_of_pos_of_nonneg (by positivity) ha
  have hθ : 0 ≤ θ := div_nonneg ha hb.le
  have hθ₁ : θ < 1 := (div_lt_one hb).mpr (lt_add_of_pos_left _ (by positivity))
  let q := (max (1/2:ℝ) θ + 1)/2
  have hq₀ : 1/2 ≤ q := by dsimp only [q]; linarith only [le_max_left (1/2:ℝ) θ]
  have hq : θ < q := by dsimp only [q]; linarith only [hθ₁,le_max_right (1/2:ℝ) θ]
  have hq₁ : q < 1 := by dsimp only [q]; linarith only [max_lt (by norm_num : (1/2:ℝ) < 1) hθ₁]
  refine ⟨R,q,hR,hq₀,hq₁,?_⟩
  intro Ω _ W ω L hL₀ v f s B D hs hB hD r hV hF hEq hEarly
  let K := ((s^4*D^2)/(2*c))/b
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let M := B^2+K/(q-θ)
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) (div_nonneg hK (sub_nonneg.mpr hq.le))
  have hAbsorb : K ≤ (q-θ)*M := by
    have hh : (q-θ)*M = K+(q-θ)*B^2 := by dsimp only [M]; field_simp [sub_ne_zero.mpr hq.ne']; ring
    rw [hh]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg _))
  have hr (k n : ℕ) : 0 < r k n := div_pos (mul_pos hs (pow_pos (by norm_num) _)) (hL₀ n)
  refine ⟨M,hM,fun k ↦ ?_⟩
  induction k with
  | zero =>
    filter_upwards with n
    intro z
    have hm : torusLocalMass (unitGaugeCube z (r 0 n) 1) (v n : UnitTorusL2) ≤ ‖(v n : UnitTorusL2)‖^2 := by
      rw [torusLocalMass,← complexL2_integral_norm_sq]
      exact setIntegral_le_integral (Lp.memLp (v n : UnitTorusL2) |>.integrable_norm_pow (p := 2) (by decide))
        (.of_forall fun _ ↦ sq_nonneg _)
    rw [pow_zero,mul_one]
    exact hm.trans ((pow_le_pow_left₀ (norm_nonneg _) (hV n) _).trans
      (le_add_of_nonneg_right (div_nonneg hK (sub_nonneg.mpr hq.le))))
  | succ k ih =>
    filter_upwards [ih,hF,hEq,hEarly k] with n hn hFn hEn hN
    intro z
    obtain ⟨ρ,hρ,U,hRρ,hρR,hρ₁,hρPi,hMono,hGn⟩ := hN
    have hLocal := hGap U (W n) (ω n) z (hr (k+1) n) hρ hRρ hρR hρ₁ hρPi hMono hGn
    have hh := hStep m (W n) (ω n) z (hr (k+1) n) hc hLocal (v n) (f n) hEn
    change torusLocalMass (unitGaugeCube z (r (k+1) n) 1) (v n : UnitTorusL2) ≤
      θ*torusLocalMass (unitGaugeCube z (2*r (k+1) n) 1) (v n : UnitTorusL2) +
      ((r (k+1) n)^4*‖f n‖^2/(2*c))/b at hh
    have hRad : 2*r (k+1) n = r k n := by dsimp only [r]; rw [pow_succ]; ring
    rw [hRad] at hh
    have hForce : ((r (k+1) n)^4*‖f n‖^2/(2*c))/b ≤ K*(1/16:ℝ)^k := by
      refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hFn 2) (pow_nonneg (hr _ _).le _))
        (by positivity)) hb.le).trans ?_
      have he : (r (k+1) n)^4*((L n)^2*D)^2 = s^4*D^2*(1/16:ℝ)^(k+1) := by
        let x := (1/2:ℝ)^(k+1)
        have hx : x^4 = (1/16:ℝ)^(k+1) := by
          dsimp only [x]
          rw [← pow_mul, Nat.mul_comm, pow_mul]
          norm_num
        change (s*x/L n)^4*((L n)^2*D)^2 = _
        rw [← hx]
        field_simp [(hL₀ n).ne'] <;> ring
      rw [he]
      have hK' : s^4*D^2*(1/16:ℝ)^(k+1)/(2*c)/b = K*(1/16:ℝ)^k*(1/16) := by
        dsimp only [K]
        rw [pow_succ]
        ring
      rw [hK']
      exact mul_le_of_le_one_right (mul_nonneg hK (pow_nonneg (by norm_num) _)) (by norm_num)
    have hq' : (1/16:ℝ) ≤ q := (by norm_num : (1/16:ℝ) ≤ 1/2).trans hq₀
    calc
      _ ≤ θ*(M*q^k)+ K*(1/16:ℝ)^k :=
        hh.trans (add_le_add (mul_le_mul_of_nonneg_left (hn z) hθ) hForce)
      _ ≤ θ*(M*q^k)+ ((q-θ)*M)*q^k := by
        exact add_le_add_left (mul_le_mul hAbsorb (pow_le_pow_left₀ (by norm_num) hq' k)
          (pow_nonneg (by norm_num) _) (mul_nonneg (sub_nonneg.mpr hq.le) hM)) _
      _ = M*q^(k+1) := by rw [pow_succ]; ring

end FixedMass
