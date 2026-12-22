import Critical.AnnulusFrozenBox
import Critical.MaskCausal
import Critical.MaskMethod

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenFoundationInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

namespace Basic

private theorem lower_half {x : ℝ} (h : x ≤ 1/2) : Real.smoothTransition x ≤ 1/2 := by
  rcases le_or_gt x 0 with hx|hx
  · rw [Real.smoothTransition.zero_of_nonpos hx]; norm_num
  have he : x ≤ 1-x := by linarith only [h]
  have hw : expNegInvGlue x ≤ expNegInvGlue (1-x) := by
    rw [expNegInvGlue,expNegInvGlue,if_neg (not_le_of_gt hx),
      if_neg (not_le_of_gt (hx.trans_le he)),Real.exp_le_exp,neg_le_neg_iff]
    exact inv_anti₀ hx he
  rw [Real.smoothTransition,div_le_iff₀ (Real.smoothTransition.pos_denom _)]
  linarith only [hw]

theorem spare (x : ℝ) : -1/8+1/64 ≤ j₀ x := by
  have hs : 0 ≤ Real.smoothTransition (2-16*x)*Real.smoothTransition (2+16*x) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have he : Real.smoothTransition (2-16*x)*Real.smoothTransition (2+16*x) ≤
      Real.smoothTransition (2+16*x) :=
    mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  rw [j₀,mul_assoc]
  rcases le_or_gt 0 x with hx|hx
  · linarith only [mul_nonneg hx hs]
  rcases le_or_gt x (-1/8) with hu|hu
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hu] : 2+16*x ≤ 0)]
    norm_num
  rcases le_or_gt (-1/8+1/64) x with hl|hl
  · exact hl.trans (le_mul_of_le_one_right hx.le (he.trans (Real.smoothTransition.le_one _)))
  have hh := he.trans (lower_half (by linarith only [hl]))
  linarith only [mul_le_mul_of_nonpos_left hh hx.le,hu]

private theorem upper_step {x : ℝ} (h : 7/8 ≤ x) : 1 ≤ Real.smoothTransition x + 1/64 := by
  rcases le_or_gt 1 x with hx|hx
  · rw [Real.smoothTransition.one_of_one_le hx];norm_num
  have hp : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 7/8) h
  have hm := sub_pos.mpr hx
  have ha : 64 ≤ Real.exp 6 := by
    rw [show (6:ℝ) = (6:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (by norm_num : (64:ℝ) ≤ (1+1)^6).trans
      (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _)
  have hb : 6 + -(1-x)⁻¹ ≤ -x⁻¹ := by
    have hu := inv_anti₀ (by norm_num : (0:ℝ)<7/8) h
    have hl := inv_anti₀ hm (by linarith only [h] : 1-x ≤ 1/8)
    linarith only [hu,hl]
  have hc : 64*expNegInvGlue (1-x) ≤ expNegInvGlue x := by
    rw [expNegInvGlue,expNegInvGlue,if_neg (not_le_of_gt hm),if_neg (not_le_of_gt hp)]
    exact (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans
      ((Real.exp_add _ _).symm.le.trans (Real.exp_le_exp.mpr hb))
  rw [←sub_le_iff_le_add,Real.smoothTransition,le_div_iff₀ (Real.smoothTransition.pos_denom x)]
  linarith only [hc,expNegInvGlue.nonneg (1-x)]



theorem upper (hd : 0 < δ) (x : ℝ) (hx : x ≤ 5*δ+δ/8) : 1 ≤ second δ x + 1/64 :=
  upper_step ((le_div_iff₀ hd).mpr (by linarith only [hx]))

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)


def probe (a : HeatSymbol) (n : ℝ) (j : ℕ) (b : Sample Z) :=
  let w := Real.sqrt (r.t (j+1))
  guarded (m.probes w) b a (pick (hd₀) s.small a) (r.pos (j+1)) (m.width.B*w) (m.C*n*w) m.H (δ₀)

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  (hn : 0 < n) (b : Sample Z)

/-- Applicable to both the physical samples and the finite tape. -/
theorem shifted (f : Rule Z) (η : ℕ → Z → C(UnitTorus,ℝ))
    (hf : ∀ j d, f.m j d = (probe m r (matrixHeat G hG) n j d).mask
      m.d (Real.sqrt_pos.mpr (r.pos (j+1))) (η j))
    {H : KineticMatrix} (hH : matrixCube H (1/8))
    (hc : ∀ t : ℝ, 0 < t →
      ‖Screen.corr (matrixHeat G hG) t - Screen.corr (matrixHeat H hH) t‖ ≤ (δ₀)/16/t)
    (fit : Fits s N n m.width.B) (hg : b.ref.D = (matrixKinetic G hG).D)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b.V ω u)) (ω : Z) :
    (f.flow r hn b).Geometry b ω (matrixHeat H hH) := by
  intro j hj
  let a := matrixHeat G hG
  let l := (f.flow r hn b).layer b j
  let w := Real.sqrt (r.t (j+1))
  let p := pick (hd₀) s.small a
  let F (d : HeatSymbol) := (m.probes w).run l.start d (r.t (j+1)) (m.C*n*w) ω
  have h₁ := m.moment hH (r.pos (j+1)) (r.unit (j+1) hj)
  have h₂ : l.start.ref = b.ref := f.principal r hn b j
  have hp : ‖Screen.corr p (r.t (j+1)) - Screen.corr (matrixHeat H hH) (r.t (j+1))‖ ≤
      (δ₀)/8/r.t (j+1) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Screen.corr a (r.t (j+1))) _).trans ?_
    exact (add_le_add (cost (hd₀) s.small (r.pos _) a) (hc _ (r.pos _))).trans_eq (by ring)
  exact boxes (u := l.full ω) (a := matrixHeat H hH) m.width (hd₀)
    (r.pos (j+1)) le_rfl (fit.patch r (j+1) hj) b l.start ω (congrArg Kinetic.D h₂)
    hG hg (hv ω) (fit.moment r hn (f.paint r hn b) b j hj ω (matrixHeat H hH) h₁)
    m.d (η j) (probe m r a n j l.start) (by rw [f.change, hf])
    m.H (fun y => min (F a y) (F p y)) spare (upper (hd₀)) hp (fun _ => rfl)

theorem geometry (f : Rule Z) (η : ℕ → Z → C(UnitTorus,ℝ))
    (hf : ∀ j d, f.m j d = (probe m r (matrixHeat G hG) n j d).mask
      m.d (Real.sqrt_pos.mpr (r.pos (j+1))) (η j))
    (fit : Fits s N n m.width.B) (hg : b.ref.D = (matrixKinetic G hG).D)
    (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, b.V ω (torusMultiplication χ u) =
      torusMultiplication χ (b.V ω u)) (ω : Z) :
    (f.flow r hn b).Geometry b ω (matrixHeat G hG) :=
  shifted m r hG hn b f η hf hG (fun _ ht => by
    rw [sub_self,norm_zero]; have := s.pos; positivity) fit hg hv ω


end Basic

end Critical.Shield.Frozen

