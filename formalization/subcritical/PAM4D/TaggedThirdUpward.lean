import PAM4D.TaggedMixed22Contraction

/-!
# The physical upward contribution to the third-profile source
-/

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

/-- Selection of the surviving coordinates in an anchored contraction.
The original anchor is already fixed at zero. -/
def taggedThirdUpwardExterior4 (e : Fin 5 → Fin 7) (z : Fin 7 → PAMTorus L) : Fin 5 → PAMTorus L :=
  fun j => z (e j)

omit [Fact (0 < L)] in
private theorem taggedThirdUpwardExterior4_diameter (e : Fin 5 → Fin 7) (z : Fin 7 → PAMTorus L) :
    uvVertexDiameter (Fin.cons (α := fun _ => PAMTorus L) 0 (taggedThirdUpwardExterior4 e z)) ≤
      uvVertexDiameter (Fin.cons (α := fun _ => PAMTorus L) 0 z) := by
  let u := Fin.cons (α := fun _ => PAMTorus L) 0 z
  let v := Fin.cons (α := fun _ => PAMTorus L) 0 (taggedThirdUpwardExterior4 e z)
  let f : Fin 6 → Fin 8 := Fin.cases 0 (fun j => (e j).succ)
  have hv (j : Fin 6) : v j = u (f j) := by
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  change uvVertexDiameter v ≤ uvVertexDiameter u
  unfold uvVertexDiameter
  refine Finset.sup'_le _ _ fun p _ => ?_
  rw [hv, hv]
  exact Finset.le_sup' (fun s : Fin 8 × Fin 8 => dist (u s.1) (u s.2)) (Finset.mem_univ (f p.1,f p.2))

/-- Removing the two internal endpoints cannot increase the physical
anchored weight of any surviving assignment. -/
theorem taggedThirdUpwardExterior4_weight {r : ℝ} (hr : 0 < r) (P : ℕ)
    (e : Fin 5 → Fin 7) (z : Fin 7 → PAMTorus L) :
    uvScaledExteriorWeight r P (taggedThirdUpwardExterior4 e z) ≤ uvScaledExteriorWeight r P z := by
  unfold uvScaledExteriorWeight
  have hD := uvVertexDiameter_nonneg (Fin.cons (α := fun _ => PAMTorus L) 0 (taggedThirdUpwardExterior4 e z))
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hD hr.le))
  exact add_le_add_left (div_le_div_of_nonneg_right (taggedThirdUpwardExterior4_diameter e z) hr.le) 1

/-- The upward term evaluated on a bounded measurable exterior test.
With the two internal endpoints first, take `i = 0`, `j = 1`, and
`e = Fin.natAdd 2`. -/
def taggedThirdUpwardTested4 (ν : Measure (Fin 7 → PAMTorus L))
    (F : (Fin 7 → PAMTorus L) → ℂ) (H : PAMTorus L → ℂ) (i j : Fin 7) (e : Fin 5 → Fin 7)
    (ψ : (Fin 5 → PAMTorus L) → ℂ) : ℂ :=
  ∫ z, F z * H (z i - z j) * ψ (taggedThirdUpwardExterior4 e z) ∂ν

/-- The physical short-clock connector costs exactly the inverse (r^2)
scale when used through its supremum bound. -/
theorem taggedMixed22Head4_sup (δ : ℝ) (hδ : δ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r : ℝ} [Fact (0 < L)], 1 ≤ L → 0 < r → r ≤ 1 →
      ∀ {m : ℂ}, 0 ≤ m.re → ∀ d : PAMTorus L, ‖taggedMixed22Head4 δ r m d‖ ≤ C * (r ^ 2)⁻¹ := by
  obtain ⟨D,hD,hHeat⟩ := periodHeat4Real_uniform
  let a := 1 - 2 * δ
  have ha : 0 < a := by dsimp [a]; linarith
  refine ⟨2 * D * (a⁻¹ ^ 2 + 1), by positivity, ?_⟩
  intro L r hL hL1 hr hr1 m hm d
  let θ := a * r ^ 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hAmp : ‖Complex.exp (-m * (r ^ 2 : ℝ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hm (sq_nonneg r))
  have hLInv : L⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL1)
  have hrSmall : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
  have hrInv : 1 ≤ (r ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos hr)).2 hrSmall
  have hLast : r ^ 2 * L⁻¹ ^ 4 ≤ (r ^ 2)⁻¹ :=
    (mul_le_of_le_one_right (sq_nonneg _) hLInv).trans (hrSmall.trans hrInv)
  have hTherm : 0 ≤ compactTorusHeat4 L θ d := periodHeat4Real_nonneg _ _ _
  change ‖((2 * r ^ 2 : ℝ) : ℂ) * Complex.exp (-m * (r ^ 2 : ℝ)) * (compactTorusHeat4 L θ d : ℂ)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hTherm,
    Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2 * r ^ 2) * (D * (θ⁻¹ ^ 2 + L⁻¹ ^ 4)) := by
      apply mul_le_mul (mul_le_of_le_one_right (by positivity) hAmp) _ hTherm (by positivity)
      exact hHeat Fact.out hθ _
    _ = 2 * D * (a⁻¹ ^ 2 * (r ^ 2)⁻¹ + r ^ 2 * L⁻¹ ^ 4) := by
      dsimp [θ]
      field_simp [ha.ne', hr.ne']
      ring
    _ ≤ 2 * D * (a⁻¹ ^ 2 * (r ^ 2)⁻¹ + (r ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hLast _) (by positivity)
    _ = _ := by ring

/-- The arity-four upward term gives the physical (O(h^3)) third-source
contribution on every exterior test at the paper's weight. The premise
is the arity-four norm itself, with its (r^{-4}) normalization restored. -/
theorem taggedThirdUpwardTested4_bound (P : ℕ) {δ : ℝ} (hδ : δ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r h A : ℝ} [Fact (0 < L)], 1 ≤ L → 0 < r → r ≤ 1 → 0 ≤ h → 0 ≤ A →
      ∀ {m : ℂ}, 0 ≤ m.re → ∀ (ν : Measure (Fin 7 → PAMTorus L)) (F : (Fin 7 → PAMTorus L) → ℂ),
        (∫⁻ z, ENNReal.ofReal (uvScaledExteriorWeight r P z) * ‖F z‖ₑ ∂ν) ≤ ENNReal.ofReal (A * r ^ 4 * h ^ 3) →
        ∀ (i j : Fin 7) (e : Fin 5 → Fin 7) (ψ : (Fin 5 → PAMTorus L) → ℂ),
          (∀ z, ‖ψ z‖ₑ ≤ ENNReal.ofReal (uvScaledExteriorWeight r P z)) →
          (r ^ 2)⁻¹ * ‖taggedThirdUpwardTested4 ν F (taggedMixed22Head4 δ r m) i j e ψ‖ ≤ C * A * h ^ 3 := by
  obtain ⟨C,hC,hConn⟩ := taggedMixed22Head4_sup δ hδ
  refine ⟨C,hC,?_⟩
  intro L r h A hL hL1 hr hr1 hh hA m hm ν F hF i j e ψ hψ
  let K := taggedMixed22Head4 (L := L) δ r m
  let c := C * (r ^ 2)⁻¹
  have hK (d : PAMTorus L) : ‖K d‖ₑ ≤ ENNReal.ofReal c := by
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (hConn hL1 hr hr1 hm d)
  have hPoint (z : Fin 7 → PAMTorus L) :
      ‖F z * K (z i - z j) * ψ (taggedThirdUpwardExterior4 e z)‖ₑ ≤
        ENNReal.ofReal c * (ENNReal.ofReal (uvScaledExteriorWeight r P z) * ‖F z‖ₑ) := by
    rw [enorm_mul, enorm_mul]
    have hW := (hψ _).trans (ENNReal.ofReal_le_ofReal (taggedThirdUpwardExterior4_weight hr P e z))
    exact (mul_le_mul' (mul_le_mul_left' (hK _) _) hW).trans_eq (by ac_rfl)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hBound : ‖taggedThirdUpwardTested4 ν F K i j e ψ‖ ≤ c * (A * r ^ 4 * h ^ 3) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm_eq_enorm, ENNReal.ofReal_mul hc]
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono hPoint).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_left' hF _
  refine (mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq ?_
  dsimp [c]
  field_simp [hr.ne']
  ring

end PAM4D
