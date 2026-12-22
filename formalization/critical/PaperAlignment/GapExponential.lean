import PaperAlignment.GapQuotient

/-! A uniformly bounded second derivative controls the first derivative
on an exponentially shrinking segment. Thus differentiating in either
endpoint preserves exponential decay, with a weaker exponent. -/
noncomputable section
namespace Critical.Shield.Endpoint
open MeasureTheory Filter Set FixedMass PAM4D
open scoped NNReal Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

variable {w : ℝ} {F : Pair → ℂ} {B : ℕ → ℝ} {D b : ℝ}

theorem SmoothBounds.remainder (hf : SmoothBounds w F B) (u : Axis w) (p : Pair)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    ‖line u F p t - F p - t • partialD u F p‖ ≤ (B 2*t)*t := by
  let f x := line u F p x - x • partialD u F p
  let g x := partialD u F (u.shift x+p) - partialD u F p
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have hh := (hasDerivAt_id' x).smul_const (partialD u F p)
    rw [one_smul] at hh
    exact (hf.derivative u p x).sub hh
  have hb (x : ℝ) (hx : x ∈ Ico 0 t) : ‖g x‖ ≤ B 2*t := by
    rcases hx.1.eq_or_lt with he|he
    · subst x
      simp only [g,map_zero,zero_add,sub_self,norm_zero]
      exact mul_nonneg (hf 2).1 ht.le
    have hh := ((hf.partial u) 1).2 u x
      (show |x| ≤ 1 from (abs_of_pos he).trans_le (hx.2.le.trans hu)) p
    change ‖x⁻¹ • g x‖ ≤ B 2 at hh
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos he,inv_mul_le_iff₀ he,mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hx.2.le (hf 2).1)
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ => (hd x).hasDerivWithinAt) hb t (right_mem_Icc.mpr ht.le)
  simpa only [f,line,map_zero,zero_add,zero_smul,sub_zero,sub_right_comm] using he

def Decays (w : ℝ) (F : Pair → ℂ) (D b : ℝ) : Prop :=
  ∀ p : Pair, ‖F p‖ ≤ D*Real.exp (-b*(dist p.1 p.2/w))

theorem Decays.partial (h : Decays w F D b) (hw : 0 < w) (hD : 0 ≤ D) (hb : 0 < b)
    (hf : SmoothBounds w F B) (u : Axis w) :
    Decays w (partialD u F) (D*Real.exp (2*b)+D+B 2) (b/2) := by
  intro p
  let t := Real.exp (-(b/2)*(dist p.1 p.2/w))
  have ht : 0 < t := Real.exp_pos _
  have hu : t ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith) (by positivity))
  have he : Real.exp (-b*(dist p.1 p.2/w)) = t*t := by
    unfold t
    rw [← Real.exp_add]
    congr 1
    ring
  let q := u.shift t+p
  have hh : dist p.1 p.2 ≤ dist q.1 q.2 + 2*w := by
    have h₁ : dist p.1 q.1 ≤ w := by
      change dist p.1 ((u.shift t).1+p.1) ≤ w
      rw [dist_comm,dist_add_self_left,←dist_zero_right]
      exact (u.fst t).trans (mul_le_of_le_one_right hw.le ((abs_of_pos ht).trans_le hu))
    have h₂ : dist q.2 p.2 ≤ w := by
      change dist ((u.shift t).2+p.2) p.2 ≤ w
      rw [dist_add_self_left,←dist_zero_right]
      exact (u.snd t).trans (mul_le_of_le_one_right hw.le ((abs_of_pos ht).trans_le hu))
    linarith only [h₁,h₂,dist_triangle p.1 q.1 p.2,dist_triangle q.1 q.2 p.2]
  have hq : ‖F q‖ ≤ D*Real.exp (2*b)*(t*t) := by
    rw [mul_assoc,← he,← Real.exp_add]
    refine (h q).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD)
    field_simp
    rw [div_le_div_iff_of_pos_right hw]
    linarith only [mul_le_mul_of_nonneg_left hh hb.le]
  have hp := h p
  rw [he] at hp
  have hr : ‖F q - F p - t • partialD u F p‖ ≤ (B 2*t)*t := hf.remainder u p ht hu
  have hi := norm_sub_le (F q-F p) (F q-F p-t • partialD u F p)
  rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hi
  apply le_of_mul_le_mul_left _ ht
  change _ ≤ t*((D*Real.exp (2*b)+D+B 2)*t)
  linarith only [hi,hr,norm_sub_le (F q) (F p),hp,hq]

end Critical.Shield.Endpoint