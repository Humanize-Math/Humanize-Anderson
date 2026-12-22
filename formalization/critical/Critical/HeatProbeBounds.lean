import Critical.RecordChart
import Critical.ScreenCount

/-! The short-time Fourier test of §13 for the full compact tensor box.
The same Gaussian envelope handles all polynomial moments. In four
dimensions its sum costs exactly the fourth inverse power of the mesh. -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D Modes
open scoped ENNReal
set_option maxHeartbeats 950000

def heatProbe (w : ℝ) (z : Record.Box) (k : Grid 4) : ℝ :=
  w^2 * (w^2 * matrixSymbol z.matrix k) * Real.exp (-(w^2*(matrixSymbol z.matrix k-1)))

theorem heatProbe_continuous (w : ℝ) (k : Grid 4) :
    Continuous (fun z : Record.Box => heatProbe w z k) := by
  have hc : Continuous (fun z : Record.Box => matrixSymbol z.matrix k) := by
    unfold matrixSymbol matrixForm
    refine continuous_const.add (continuous_finset_sum _ (fun i _ =>
      continuous_finset_sum _ (fun j _ => ?_)))
    exact ((Record.Box.continuous_G 0 1 zero_le_one i j).mul continuous_const).mul continuous_const
  exact (continuous_const.mul (continuous_const.mul hc)).mul
    (continuous_const.mul (hc.sub continuous_const)).neg.rexp

theorem heatProbe_neg (w : ℝ) (z : Record.Box) (k : Grid 4) :
    heatProbe w z (-k) = heatProbe w z k := by
  simp [heatProbe,matrixSymbol,matrixForm,periodicFrequency,gridPoint]

private def profile (w : ℝ) (k : Grid 4) := Real.exp (-(w^2*frequency k/4))

private theorem nonneg_freq (k : Grid 4) : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem profile_pos (w : ℝ) (k : Grid 4) : 0 < profile w k := Real.exp_pos _

private theorem profile_unit (w : ℝ) (k : Grid 4) : profile w k ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg (mul_nonneg (sq_nonneg _) (nonneg_freq _)) (by norm_num)))

private theorem profile_eq (w : ℝ) (k : Grid 4) :
    profile w k = gaussianProfile ((2*Real.pi)^2/4) (gridPoint w k) := by
  have hf : periodicFrequency 1 k = (2 * Real.pi) • gridPoint 1 k := by
    funext j
    simp [periodicFrequency,gridPoint,Pi.smul_apply]
  have hg : gridPoint w k = w • gridPoint 1 k := by
    funext j
    simp [gridPoint,Pi.smul_apply]
  change Real.exp (-(w^2*squareSum (periodicFrequency 1 k)/4)) = _
  rw [gaussianProfile,hg,hf,squareSum_smul,squareSum_smul]
  congr 1
  ring

private theorem profile_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 →
    Summable (profile w) ∧ w^4 * (∑' k, profile w k) ≤ C := by
  obtain ⟨C,hC,h⟩ := gaussianProfile_lattice_bound (a := (2*Real.pi)^2/4) (by positivity)
  refine ⟨2*C.toReal,by positivity,?_⟩
  intro w hw h₁
  have hn (k : Grid 4) := (profile_pos w k).le
  have hh : (∑' k, ENNReal.ofReal (profile w k)) ≤ C * (1 + ENNReal.ofReal (w⁻¹ ^ 4)) := by
    simpa only [profile_eq,sub_zero] using h w hw (0 : Coordinates 4)
  have hf : C * (1 + ENNReal.ofReal (w⁻¹ ^ 4)) < ⊤ :=
    ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.ofReal_lt_top⟩)
  have hs : Summable (profile w) := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using ENNReal.summable_toReal (hh.trans_lt hf).ne
  have hb := ENNReal.toReal_mono hf.ne hh
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs, ENNReal.toReal_ofReal (tsum_nonneg hn),
    ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity : 0 ≤ w⁻¹ ^ 4)] at hb
  refine ⟨hs,(mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ w^4)).trans ?_⟩
  have hi := one_le_pow₀ ((one_le_inv₀ hw).mpr h₁) (n := 4)
  calc
    _ ≤ w^4 * (C.toReal * (w⁻¹ ^ 4 + w⁻¹ ^ 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_right hi _)
        ENNReal.toReal_nonneg) (by positivity)
    _ = _ := by rw [inv_pow]; field_simp; ring

/-- Trace of the massive semigroup, uniformly also at long times.
For times above one the mass damps the zero mode. -/
theorem heat_trace : ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ}, 0 < s →
    ∀ (z : Record.Box) (I : Finset (Grid 4)),
      s^2 * (∑ k ∈ I, Real.exp (-(s*matrixSymbol z.matrix k/2))) ≤ C := by
  obtain ⟨C,hC,h⟩ := profile_sum
  refine ⟨32*C,by positivity,?_⟩
  intro s hs z I
  have hg (k : Grid 4) : 1+frequency k ≤ 2*matrixSymbol z.matrix k :=
    (matrixHeat z.matrix z.cube).lower k
  rcases le_total s 1 with hm | hm
  · obtain ⟨ha,hb⟩ := h (Real.sqrt_pos.mpr hs) (Real.sqrt_le_one.mpr hm)
    rw [show Real.sqrt s ^ 4 = s^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hs.le]] at hb
    refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum ?_).trans
      (ha.sum_le_tsum I (fun k _ => (profile_pos _ k).le))) (sq_nonneg _)).trans
        (hb.trans (by linarith only [hC]))
    intro k _
    rw [profile,Real.sq_sqrt hs.le,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (hg k) hs.le,hs]
  · obtain ⟨ha,hb⟩ := h zero_lt_one le_rfl
    rw [one_pow,one_mul] at hb
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum ?_).trans ((Finset.mul_sum I _ 32).symm.trans_le
      (mul_le_mul_of_nonneg_left ((ha.sum_le_tsum I (fun k _ => (profile_pos _ k).le)).trans hb)
        (by norm_num)))
    intro k _
    have hp : s^2 ≤ 32*Real.exp (s/4) := by
      have hu := Real.pow_div_factorial_le_exp (s/4) (by positivity) 2
      norm_num [Nat.factorial] at hu
      linarith only [hu]
    refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans ?_
    rw [mul_assoc,← Real.exp_add,profile,one_pow,one_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (hg k) hs.le,
      mul_le_mul_of_nonneg_right hm (nonneg_freq k)]

private def coeff (m : ℕ) : ℝ := 2*4^m*(Nat.factorial (m+1):ℝ)*Real.exp 1

private theorem coeff_pos (m : ℕ) : 0 < coeff m := by
  unfold coeff
  positivity

theorem heatProbe_nonneg (w : ℝ) (z : Record.Box) (k : Grid 4) : 0 ≤ heatProbe w z k := by
  have he : 0 < matrixSymbol z.matrix k := (matrixHeat z.matrix z.cube).pos k
  unfold heatProbe
  positivity

private theorem scaled {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (m : ℕ)
    (z : Record.Box) (k : Grid 4) :
    (w^2 * (1+frequency k))^m * |heatProbe w z k| ≤ coeff m * w^2 * profile w k := by
  let a := matrixSymbol z.matrix k
  let b := w^2*a/2
  have ha : 0 < a := (matrixHeat z.matrix z.cube).pos k
  have hb : 0 < b := by unfold b; positivity
  have hx : 1+frequency k ≤ 2*a := (matrixHeat z.matrix z.cube).lower k
  have hx' : w^2*(1+frequency k) ≤ 4*b := by
    unfold b
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg w)]
  have he : Real.exp (b + -(w^2*(a-1))) ≤ Real.exp 1 * profile w k := by
    rw [profile,← Real.exp_add,Real.exp_le_exp]
    unfold b
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg w),
      pow_le_one₀ hw.le h₁ (n := 2),sq_nonneg w]
  have hy : 0 ≤ w^2*(1+frequency k) :=
    mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (nonneg_freq _))
  have hm := pow_le_pow_left₀ hy hx' m
  have hf := (div_le_iff₀ (by positivity : 0 < (Nat.factorial (m+1):ℝ))).mp
    (Real.pow_div_factorial_le_exp b hb.le (m+1))
  rw [abs_of_nonneg (heatProbe_nonneg _ _ _)]
  calc
    _ = 2*w^2*((w^2*(1+frequency k))^m*b)*Real.exp (-(w^2*(a-1))) := by
      unfold heatProbe b a
      ring
    _ ≤ 2*w^2*((4*b)^m*b)*Real.exp (-(w^2*(a-1))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hm hb.le) (by positivity)) (Real.exp_pos _).le
    _ = 2*w^2*4^m*b^(m+1)*Real.exp (-(w^2*(a-1))) := by
      rw [mul_pow,pow_succ]
      ring
    _ ≤ 2*w^2*4^m*(Real.exp b * (Nat.factorial (m+1):ℝ))*Real.exp (-(w^2*(a-1))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) (Real.exp_pos _).le
    _ = (2*w^2*4^m*(Nat.factorial (m+1):ℝ))*Real.exp (b + -(w^2*(a-1))) := by
      rw [Real.exp_add]
      ring
    _ ≤ (2*w^2*4^m*(Nat.factorial (m+1):ℝ))*(Real.exp 1 * profile w k) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by unfold coeff; ring

private theorem weighted {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (m : ℕ)
    (z : Record.Box) (k : Grid 4) :
    (1+frequency k)^m * |heatProbe w z k| ≤
      (coeff m * (w⁻¹)^(2*m) * w^2) * profile w k := by
  calc
    _ = (w⁻¹)^(2*m) * ((w^2*(1+frequency k))^m * |heatProbe w z k|) := by
      rw [mul_pow,← pow_mul,← mul_assoc,← mul_assoc,← mul_pow,inv_mul_cancel₀ hw.ne',one_pow,one_mul]
    _ ≤ (w⁻¹)^(2*m) * (coeff m * w^2 * profile w k) :=
      mul_le_mul_of_nonneg_left (scaled hw h₁ m z k) (by positivity)
    _ = _ := by ring

/-- All absolute polynomial moments have a common summable envelope
at fixed w, uniformly over the entire tensor box. -/
theorem heatProbe_envelope {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (m : ℕ) :
    ∃ a : Grid 4 → ℝ, Summable a ∧ ∀ z k,
      (1+frequency k)^m * |heatProbe w z k| ≤ a k := by
  obtain ⟨_,_,h⟩ := profile_sum
  exact ⟨_,(h hw h₁).1.mul_left (coeff m * (w⁻¹)^(2*m) * w^2),weighted hw h₁ m⟩

theorem heatProbe_summable_weighted {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1)
    (z : Record.Box) (m : ℕ) :
    Summable (fun k => (1+frequency k)^m * |heatProbe w z k|) := by
  obtain ⟨_,hs,hh⟩ := heatProbe_envelope hw h₁ m
  exact hs.of_nonneg_of_le (fun k => mul_nonneg
    (pow_nonneg (add_nonneg zero_le_one (nonneg_freq _)) _) (abs_nonneg _)) (hh z)

theorem heatProbe_majorant {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z k, (1+frequency k)^22 * |heatProbe w z k| ≤ M := by
  have hc := coeff_pos 22
  exact ⟨coeff 22 * (w⁻¹)^(2*22) * w^2,by positivity,fun z k =>
    (weighted hw h₁ 22 z k).trans (mul_le_of_le_one_right (by positivity) (profile_unit _ _))⟩

private theorem weighted_square {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1)
    (m : ℕ) (z : Record.Box) (k : Grid 4) :
    (1+frequency k)^(m*2) * (heatProbe w z k)^2 ≤
      (coeff m ^ 2 * (w⁻¹)^(4*m) * w^4) * profile w k := by
  have hn := mul_nonneg (pow_nonneg (add_nonneg zero_le_one (nonneg_freq k)) m)
    (abs_nonneg (heatProbe w z k))
  have hs := pow_le_pow_left₀ hn (weighted hw h₁ m z k) 2
  rw [mul_pow,sq_abs,← pow_mul,mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,
    show 2*m*2 = 4*m by omega] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (by
    rw [sq]; exact mul_le_of_le_one_left (profile_pos _ _).le (profile_unit _ _)) (by positivity))

theorem heatProbe_summable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box) :
    Summable (fun k => (heatProbe w z k)^2) := by
  obtain ⟨_,_,h⟩ := profile_sum
  refine ((h hw h₁).1.mul_left (coeff 0 ^ 2 * w^4)).of_nonneg_of_le (fun _ => sq_nonneg _) ?_
  intro k
  simpa only [Nat.zero_mul,Nat.mul_zero,pow_zero,one_mul,mul_one] using weighted_square hw h₁ 0 z k

private theorem heat_sum {w A : ℝ} (hw : 0 < w) (h₁ : w ≤ 1)
    (hm : Summable (profile w)) (hb : w^4 * (∑' k, profile w k) ≤ A)
    (z : Record.Box) (m : ℕ) :
    (∑' k, (1+frequency k)^(m*2) * (heatProbe w z k)^2) ≤
      (coeff m ^ 2 * A) * (w⁻¹)^(4*m) := by
  have hs := hm.mul_left (coeff m ^ 2 * (w⁻¹)^(4*m) * w^4)
  have hc := hs.of_nonneg_of_le (fun k => mul_nonneg
    (pow_nonneg (add_nonneg zero_le_one (nonneg_freq k)) (m*2)) (sq_nonneg _))
    (weighted_square hw h₁ m z)
  refine (hc.tsum_le_tsum (weighted_square hw h₁ m z) hs).trans ?_
  rw [hm.tsum_mul_left,mul_assoc _ (w^4)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ coeff m ^ 2 * (w⁻¹)^(4*m))).trans_eq
    (by ring)

theorem heatProbe_bounds :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ z,
      (∀ k, (heatProbe w z k)^2 ≤ B*w^4) ∧
      (∑' k, (heatProbe w z k)^2) ≤ C ∧
      (∑' k, (1+frequency k)^16 * (heatProbe w z k)^2) ≤ C * w⁻¹^32 := by
  obtain ⟨A,hA,h⟩ := profile_sum
  let C := max (coeff 0 ^ 2 * A) (coeff 8 ^ 2 * A)
  refine ⟨coeff 0 ^ 2,C,sq_nonneg _,le_max_of_le_left (by positivity),?_⟩
  intro w hw h₁ z
  obtain ⟨hm,hb⟩ := h hw h₁
  refine ⟨fun k => ?_,?_,?_⟩
  · have hs : (heatProbe w z k)^2 ≤ (coeff 0 ^ 2 * w^4) * profile w k := by
      simpa only [Nat.zero_mul,Nat.mul_zero,pow_zero,one_mul,mul_one] using
        weighted_square hw h₁ 0 z k
    exact hs.trans (mul_le_of_le_one_right (by positivity) (profile_unit _ _))
  · refine le_trans ?_ (le_max_left _ _)
    simpa only [Nat.zero_mul,Nat.mul_zero,pow_zero,one_mul,mul_one] using heat_sum hw h₁ hm hb z 0
  · exact (heat_sum hw h₁ hm hb z 8).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Critical.ShortTest
