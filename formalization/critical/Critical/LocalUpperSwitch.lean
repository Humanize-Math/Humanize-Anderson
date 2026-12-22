import Critical.MaskMethod

/-! A common Lipschitz bound for the two scalar switches and the
normalized local average. Only equality of the auxiliary input at the
point of evaluation is used. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

private theorem integral_piece {Z : Type} [MeasurableSpace Z] (b : Choice Z)
    (d : Density) {w : ℝ} (hw : 0 < w) (u : Z) (x : UnitTorus) :
    Integrable (fun y => d.ρ hw (x,y) * b.F u y) (volume : Measure UnitTorus) := by
  have hf : Measurable (b.F u) := b.measurable.comp measurable_prodMk_left
  refine (integrable_const ‖d.kernel hw‖).mono'
    ((((d.continuous hw).measurable.comp measurable_prodMk_left).mul hf).aestronglyMeasurable)
    (.of_forall fun y => ?_)
  rw [norm_mul,Real.norm_of_nonneg (b.range u y).1]
  exact (mul_le_of_le_one_right (norm_nonneg _) (b.range u y).2).trans
    ((d.kernel hw).norm_coe_le_norm (x-y))

theorem Choice.delta {Z : Type} [MeasurableSpace Z] (b : Choice Z)
    (d : Density) {w : ℝ} (hw : 0 < w) (u v : Z) (x : UnitTorus) {E : ℝ}
    (h : ∀ y, dist x y ≤ w → |b.F u y - b.F v y| ≤ E) :
    |b.smooth d hw u x - b.smooth d hw v x| ≤ E := by
  have hc : Continuous (fun y => d.ρ hw (x,y)) :=
    (d.continuous hw).comp (continuous_const.prodMk continuous_id)
  have hi := hc.integrable_of_hasCompactSupport (μ := (volume : Measure UnitTorus))
    (HasCompactSupport.of_compactSpace _)
  rw [smooth,smooth,← integral_sub (integral_piece b d hw u x) (integral_piece b d hw v x),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mul_const E) (.of_forall fun y => ?_)).trans_eq ?_
  · rcases le_or_gt (dist x y) w with hy|hy
    · rw [← mul_sub,norm_mul,Real.norm_of_nonneg (d.nonneg hw _ _),Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h y hy) (d.nonneg hw _ _)
    · simp [d.support hw x y hy]
  · rw [integral_mul_const,d.unit hw x,one_mul]

open Real

private def clamp (x : ℝ) := max (min x 1) 0

private theorem clamp_mem (x : ℝ) : clamp x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (min_le_right _ _) zero_le_one⟩

private theorem clamp_eq (x : ℝ) : smoothTransition (clamp x) = smoothTransition x := by
  rcases le_total x 0 with h|h
  · rw [smoothTransition.zero_of_nonpos (by
      unfold clamp; exact max_le ((min_le_left _ _).trans h) le_rfl),
      smoothTransition.zero_of_nonpos h]
  rcases le_total x 1 with h'|h'
  · rw [clamp,min_eq_left h',max_eq_left h]
  rw [clamp,min_eq_right h',max_eq_left zero_le_one,smoothTransition.one_of_one_le le_rfl,
    smoothTransition.one_of_one_le h']

def Switch (L : ℝ) : Prop :=
  ∀ x y : ℝ, |smoothTransition x - smoothTransition y| ≤ L*|x-y|

theorem switch_exists : ∃ L : ℝ, 0 < L ∧ Switch L := by
  have hf : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  have hc : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max 1 C,hc,fun x y => ?_⟩
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hf.differentiable le_rfl z)
    (fun z hz => (hC z hz).trans (le_max_right 1 C)) (clamp_mem y) (clamp_mem x)
  rw [clamp_eq,clamp_eq,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  exact (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le le_rfl (by rw [sub_self,abs_zero]; exact abs_nonneg _)))

theorem Switch.decision_bound {L H δ x y x' y' E : ℝ} (h : Switch L) (hl : 0 ≤ L)
    (hH : 0 < H) (hd : 0 < δ) (hx : |x-x'| ≤ E) (hy : |y-y'| ≤ E) :
    |decision H δ x y - decision H δ x' y'| ≤ (L/H+L/δ)*E := by
  have hx' : |first H x - first H x'| ≤ L/H*E := by
    refine (h _ _).trans ?_
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hH,div_mul_eq_mul_div,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx hH.le) hl
  have hy' : |second δ y - second δ y'| ≤ L/δ*E := by
    refine (h _ _).trans ?_
    rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos hd,abs_sub_comm,
      div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hy hd.le) hl
  have h₁ : |1-second δ y| ≤ 1 := by
    unfold second
    rw [abs_of_nonneg (sub_nonneg.mpr (smoothTransition.le_one _))]
    exact sub_le_self _ (smoothTransition.nonneg _)
  have h₂ : |1-first H x'| ≤ 1 := by
    unfold first
    rw [abs_of_nonneg (sub_nonneg.mpr (smoothTransition.le_one _))]
    exact sub_le_self _ (smoothTransition.nonneg _)
  rw [decision,decision,show first H x + (1-first H x)*second δ y -
    (first H x' + (1-first H x')*second δ y') =
    (first H x - first H x')*(1-second δ y) + (1-first H x')*(second δ y-second δ y') by ring,
    add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₁).trans hx'
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₂).trans hy'

theorem Choice.mask_diff {Z : Type} [MeasurableSpace Z] (b : Choice Z)
    (d : Density) {w : ℝ} (hw : 0 < w) (η : Z → C(UnitTorus,ℝ))
    {u v : Z} {x : UnitTorus} {E L : ℝ} (hs : Switch L) (hl : 0 ≤ L)
    (he : η u x = η v x) (h : ∀ y, dist x y ≤ w → |b.F u y - b.F v y| ≤ E) :
    |b.mask d hw η u x - b.mask d hw η v x| ≤ 2*L*E := by
  change |ψ (b.smooth d hw u x + j₀ (η u x)) - ψ (b.smooth d hw v x + j₀ (η v x))| ≤ _
  rw [he,ψ,ψ]
  refine (hs _ _).trans ?_
  rw [sub_sub_sub_cancel_right,← mul_sub,add_sub_add_right_eq_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),mul_comm 2 L,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b.delta d hw u v x h)
    (by norm_num : (0:ℝ) ≤ 2)) hl

namespace Method
variable {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (a : RealAxis.HeatSymbol)

def Allowed (s : Setup β) (a c : RealAxis.HeatSymbol) : Prop := c = a ∨ c = sensorRef s a

theorem Allowed.above {a c : RealAxis.HeatSymbol} (h : Allowed s a c) :
    Frozen.Above a c := by
  rcases h with rfl|rfl
  · exact fun _ => le_rfl
  exact Frozen.above (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) s.small a

theorem Allowed.matrix {G : KineticMatrix} {hG : matrixCube G (1/8)} {c : RealAxis.HeatSymbol}
    (h : Allowed s (matrixHeat G hG) c) :
    ∃ H, ∃ hH : matrixCube H (1/8), c = matrixHeat H hH := by
  rcases h with rfl|rfl
  · exact ⟨_,hG,rfl⟩
  exact Frozen.realization (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) s.small hG

private theorem min_error {a b c d E : ℝ} (h : |a-b| ≤ E) (g : |c-d| ≤ E) :
    |min a c - min b d| ≤ E := by
  rw [abs_sub_le_iff]
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp h
  obtain ⟨g₁,g₂⟩ := abs_sub_le_iff.mp g
  constructor
  · rw [min_def b d]; split <;> linarith [min_le_left a c,min_le_right a c]
  · rw [min_def a c]; split <;> linarith [min_le_left b d,min_le_right b d]

def switchCost (L : ℝ) := 2*L*(L/m.H+L/(10*s.δ))

theorem switchCost_pos {L : ℝ} (hl : 0 < L) : 0 < m.switchCost L := by
  have := m.pos
  have := s.pos
  unfold switchCost
  positivity

theorem mask_diff {Z : Type} [MeasurableSpace Z] (j : ℕ) (b : Sample Z)
    (η : Z → C(UnitTorus,ℝ)) {u v : Z} {x : UnitTorus} {E L : ℝ}
    (hs : Switch L) (hl : 0 ≤ L) (he : η u x = η v x)
    (h : ∀ y, dist y x ≤ 2 * Real.sqrt (r.t (j+1)) →
      ∀ b' : RealAxis.HeatSymbol, Allowed s a b' →
      let w := Real.sqrt (r.t (j+1))
      let p := m.probes w
      let g := fun z => Screen.rayleigh b' (Screen.form (b.A z)) (r.t (j+1)) (testing (m.width.B*w) y)
      |p.run b b' (r.t (j+1)) (m.C*n*w) u y - p.run b b' (r.t (j+1)) (m.C*n*w) v y| ≤ E ∧
        |g u - g v| ≤ E) :
    |(m.test r a n j b).mask m.d (Real.sqrt_pos.mpr (r.pos (j+1))) η u x -
      (m.test r a n j b).mask m.d (Real.sqrt_pos.mpr (r.pos (j+1))) η v x| ≤
      m.switchCost L * E := by
  rw [switchCost,mul_assoc (2*L)]
  apply Choice.mask_diff _ _ _ _ hs hl he
  intro y hy
  rw [dist_comm] at hy
  have hh := h y (by linarith only [hy,Real.sqrt_nonneg (r.t (j+1))])
  obtain ⟨h₂,h₃⟩ := hh _ (Or.inr rfl)
  exact hs.decision_bound hl m.pos (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)
    (min_error (hh _ (Or.inl rfl)).1 h₂) h₃

end Method
end Critical.Shield
