import Critical.OriginPolar

/-! Control the difference of the centered squares by the
second moments of two errors and two leading terms. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open MeasureTheory
variable {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure Ω} {U X : Ω → ℝ} {Y Z : Ω → ℂ} {α h : ℝ}

structure SquareBound (μ : Measure Ω) (f : Ω → E) (A : ℝ) : Prop where
  pos : 0 ≤ A
  int : Integrable (fun z => ‖f z‖^2) μ
  bound : (∫ z, ‖f z‖^2 ∂μ) ≤ A^2

theorem square_mem {f : Ω → ℝ} (hn : ∀ z, 0 ≤ f z)
    (hi : Integrable (fun z => f z^2) μ) : MemLp f 2 μ := by
  have he : AEStronglyMeasurable f μ := by
    have hh := Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
    exact hh.congr (.of_forall fun z => Real.sqrt_sq (hn z))
  exact (memLp_two_iff_integrable_sq he).mpr hi

theorem square_cross {f g : Ω → ℝ} {B : ℝ} (hp : ∀ z, 0 ≤ f z) (hq : ∀ z, 0 ≤ g z)
    (hi : Integrable (fun z => f z^2) μ) (hj : Integrable (fun z => g z^2) μ)
    (ha' : 0 ≤ A) (hb' : 0 ≤ B)
    (h₁ : (∫ z, f z^2 ∂μ) ≤ A^2) (h₂ : (∫ z, g z^2 ∂μ) ≤ B^2) :
    Integrable (fun z => f z*g z) μ ∧ (∫ z, f z*g z ∂μ) ≤ A*B := by
  have ha := square_mem hp hi
  have hb := square_mem hq hj
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := f) (g := g) (.of_forall hp) (.of_forall hq) (by simpa using ha) (by simpa using hb)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hs
  exact ⟨ha.integrable_mul hb,hs.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨ha',h₁⟩)
    (Real.sqrt_le_iff.mpr ⟨hb',h₂⟩) (Real.sqrt_nonneg _) ha')⟩

theorem SquareBound.cross {f : Ω → E} {g : Ω → F} {B : ℝ}
    (p : SquareBound μ f A) (q : SquareBound μ g B) :
    Integrable (fun z => ‖f z‖ * ‖g z‖) μ ∧ (∫ z, ‖f z‖ * ‖g z‖ ∂μ) ≤ A*B :=
  square_cross (f := fun z => ‖f z‖) (g := fun z => ‖g z‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) p.int q.int p.pos q.pos p.bound q.bound

theorem polar_compare (ht : 0 < t) (ha : 0 < α) (ha' : α ≤ 1) (hh : |h| ≤ α^3/16)
    (hu : SquareBound μ U (t*α)) (hy : SquareBound μ Y (t*α))
    (hx : SquareBound μ (fun z => (X z : ℂ)-Y z) (t*α^4/16))
    (hd : SquareBound μ (fun z => deviation h (U z) (Y z) (Z z)) (|h| * (t*α^4/16)))
    (hi : Integrable (fun z => X z * U z) μ) (hz : Integrable (fun z => ‖Z z‖^2) μ) :
    |h*(2*∫ z, X z * U z ∂μ)-((∫ z, ‖Z z‖^2 ∂μ)-(∫ z, ‖Y z‖^2 ∂μ))| ≤
      |h| * (t^2*α^5/2) := by
  obtain ⟨hi₁,h₁⟩ := hx.cross hu
  obtain ⟨hi₂,h₂⟩ := hy.cross hd
  have hi₃ := hu.int
  have h₃ := hu.bound
  simp only [Real.norm_eq_abs,sq_abs] at hi₁ h₁ hi₃ h₃
  have hj := (((hi₁.const_mul (2*|h|)).add (hi₂.const_mul 2)).add
    (hi₃.const_mul (2*h^2))).add (hd.int.const_mul 2)
  have he := integral_mono ((((hi.const_mul 2).const_mul h).sub (hz.sub' hy.int)).abs) hj
    (fun z => by simpa only [Pi.sub_apply,Pi.add_apply,abs_mul,mul_assoc] using
      point_error h (X z) (U z) (Y z) (Z z))
  simp only [Pi.add_apply,Pi.sub_apply] at he
  rw [← integral_const_mul,← integral_const_mul,← integral_sub hz hy.int,
    ← integral_sub ((hi.const_mul 2).const_mul h) (hz.sub' hy.int)]
  refine abs_integral_le_integral_abs.trans (he.trans ?_)
  have hi₄ : Integrable (fun z => 2*|h| * (‖(X z:ℂ)-Y z‖ * |U z|) +
      2*(‖Y z‖ * ‖deviation h (U z) (Y z) (Z z)‖)) μ :=
    (hi₁.const_mul _).add (hi₂.const_mul _)
  have hi₅ : Integrable (fun z => 2*|h| * (‖(X z:ℂ)-Y z‖ * |U z|) +
      2*(‖Y z‖ * ‖deviation h (U z) (Y z) (Z z)‖) + 2*h^2*U z^2) μ :=
    hi₄.add (hi₃.const_mul _)
  rw [integral_add hi₅ (hd.int.const_mul _),integral_add hi₄ (hi₃.const_mul _),
    integral_add (hi₁.const_mul _) (hi₂.const_mul _)]
  simp only [integral_const_mul]
  exact (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) (mul_le_mul_of_nonneg_left h₂ zero_le_two))
    (mul_le_mul_of_nonneg_left h₃ (by positivity))) (mul_le_mul_of_nonneg_left hd.bound zero_le_two)).trans
    (sum_error ht ha ha' hh)

end Critical.Tangent.Origin
