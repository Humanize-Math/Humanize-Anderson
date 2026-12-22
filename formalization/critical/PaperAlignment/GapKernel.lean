import PaperAlignment.GapHeat

/-! Any uniform zeroth-order exponential kernel bound at every
positive sufficiently small smoothing time implies a uniform bound
for all mixed endpoint derivatives of every fixed order. -/
noncomputable section
namespace Critical.Shield.Endpoint
open MeasureTheory Filter Set FixedMass PAM4D
open scoped NNReal Topology FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

variable {A : ℝ → UnitTorusOperator → Prop} {k : ℕ} {σ w : ℝ}

def Family (A : ℝ → UnitTorusOperator → Prop) (k : ℕ) : Prop :=
  ∀ {σ : ℝ} (hσ : 0 < σ), σ ≤ 1/4 → ∃ D b : ℝ, 0 ≤ D ∧ 0 < b ∧
  ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 → ∀ V, A w V →
  Decays w (physicalHeatSmoothedKernel (mul_pos hσ (sq_pos_of_pos hw)) V) (D/w^k) b

theorem Family.bounds (h : Family A k) (n : ℕ) (hσ : 0 < σ) (hu : σ ≤ 1/8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 → ∀ V, A w V →
      Bounds w n (physicalHeatSmoothedKernel (mul_pos hσ (sq_pos_of_pos hw)) V) (C/w^k) := by
  induction n generalizing σ with
  | zero =>
    obtain ⟨D,b,hD,hb,hb'⟩ := h hσ (by linarith)
    refine ⟨D,hD,?_⟩
    intro w hw hw' V hV p
    refine (hb' hw hw' V hV p).trans (mul_le_of_le_one_right (by positivity) ?_)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  | succ n ih =>
    obtain ⟨C,hC,hc⟩ := ih (half_pos hσ) (by linarith)
    obtain ⟨D,hD,hd⟩ := gain (half_pos hσ) (by linarith)
    refine ⟨C*D, by positivity, ?_⟩
    intro w hw hw' V hV
    have hh := hd hw hw' (by positivity : 0 ≤ C/w^k) n V (hc hw hw' V hV)
    have he (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s = t) :
        physicalHeatSmoothedKernel hs V = physicalHeatSmoothedKernel ht V := by subst t; rfl
    rw [he _ _ _ (mul_pos hσ (sq_pos_of_pos hw)) (by ring),
      show C / w ^ k * D = C * D / w ^ k by ring] at hh
    exact hh

def mixed (u : ℕ → Axis w) (F : Pair → ℂ) : ℕ → Pair → ℂ
  | 0 => F
  | n+1 => partialD (u n) (mixed u F n)

theorem SmoothBounds.mixed {F : Pair → ℂ} {B : ℕ → ℝ} (hf : SmoothBounds w F B)
    (u : ℕ → Axis w) (n : ℕ) :
    SmoothBounds w (mixed u F n) (fun i => B (i+n)) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Endpoint.mixed]
    simpa only [Nat.add_right_comm _ 1 n,Nat.add_assoc] using ih.partial (u n)

theorem Family.smooth (h : Family A k) (hσ : 0 < σ) (hu : σ ≤ 1/8) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 → ∀ V, A w V →
      SmoothBounds w (physicalHeatSmoothedKernel (mul_pos hσ (sq_pos_of_pos hw)) V)
        (fun i => B i / w^k) := by
  choose B hB hb using fun n => h.bounds n hσ hu
  exact ⟨B,hB,fun hw hw' V hV n =>
    ⟨div_nonneg (hB n) (pow_nonneg hw.le k),hb n hw hw' V hV⟩⟩

def Estimates (A : ℝ → UnitTorusOperator → Prop) (k : ℕ) : Prop :=
  ∀ {σ : ℝ} (hσ : 0 < σ), σ ≤ 1/8 → ∀ n : ℕ, ∃ D b : ℝ, 0 ≤ D ∧ 0 < b ∧
    ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 → ∀ V, A w V → ∀ u : ℕ → Axis w,
    let F := physicalHeatSmoothedKernel (mul_pos hσ (sq_pos_of_pos hw)) V
    Decays w (mixed u F n) (D/w^k) b ∧
    ∀ (p : Pair) (x : ℝ), HasDerivAt (line (u n) (mixed u F n) p)
      (mixed u F (n+1) ((u n).shift x+p)) x

theorem Family.derivatives (h : Family A k) : Estimates A k := by
  intro σ hσ hu n
  obtain ⟨B,hB,hf⟩ := h.smooth hσ hu
  induction n with
  | zero =>
    obtain ⟨D,b,hD,hb,hd⟩ := h hσ (by linarith)
    refine ⟨D,b,hD,hb,?_⟩
    intro w hw hw' V hV u F
    exact ⟨hd hw hw' V hV,(hf hw hw' V hV).derivative (u 0)⟩
  | succ n ih =>
    obtain ⟨D,b,hD,hb,hd⟩ := ih
    refine ⟨D*Real.exp (2*b)+D+B (2+n),b/2, by have := hB (2+n); positivity,half_pos hb,?_⟩
    intro w hw hw' V hV u F
    have hs := hf hw hw' V hV
    have hl := (hd hw hw' V hV u).1.partial hw (by positivity) hb (hs.mixed u n) (u n)
    rw [show D/w^k*Real.exp (2*b) + D/w^k + B (2+n)/w^k =
      (D*Real.exp (2*b)+D+B (2+n))/w^k by ring] at hl
    exact ⟨hl,(hs.mixed u (n+1)).derivative (u (n+1))⟩

end Critical.Shield.Endpoint