import Critical.AnnulusFreeOuter

/-! The enlarged dependence radius in the displaced test is paid
for by the exact row sum of squares. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance whirlSightInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

def sightCost (Q R g P d₀ : ℝ) (L : ℕ) :=
  |d₀⁻¹| * (Q*(Q*(R*g)*(P*(16*Q*(size L)⁻¹))) + Q*(Q*g*(P*(16*(Q*R)*(size L)⁻¹))))

theorem sight_budget {Q R g P d₀ : ℝ} {L : ℕ} (hq : 4096 ≤ Q) (hr : 0 ≤ R)
    (hg : 0 < g) (hd : g/4 ≤ |d₀|) (hp : 0 ≤ P) (hp' : P ≤ Q) (hl : 0 < L) :
    colours (8*L) * sightCost Q R g P d₀ L ≤ Q^12*R := by
  have hh : 1 ≤ Q := by linarith
  have h₀ : |d₀⁻¹| ≤ 4/g := by
    rw [abs_inv,← one_div,div_le_div_iff₀ (by linarith) hg]
    linarith
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hs := size_pos hl
  have hc : colours (8*L) ≤ 100 * size L := by
    unfold colours size
    push_cast
    nlinarith
  unfold sightCost
  calc
    _ ≤ 100 * size L * (4/g * (Q*(Q*(R*g)*(Q*(16*Q*(size L)⁻¹))) +
        Q*(Q*g*(Q*(16*(Q*R)*(size L)⁻¹))))) := by
      have hh' := colours_nn (8*L)
      gcongr
    _ = 12800 * Q^4 * R := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hr
      have h₁ : 12800 ≤ Q^8 := le_trans (show 12800 ≤ Q^2 by nlinarith)
        (pow_le_pow_right₀ hh (by decide))
      simpa only [← pow_add] using mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ Q^4 by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n L : ℕ} {B A w : ℝ} {Z Y : Cell n → Ω → ℝ}
    {r : Regions UnitTorus μ} {x : UnitTorus}

omit [IsProbabilityMeasure μ] in
theorem Row.item (h : Row r x w A Y) (i : Cell n) : Bill μ (Y i) A :=
  ⟨h.nn,h.centered.measured i,
    (ENNReal.le_ofReal_iff_toReal_le (h.centered.mem i).2.ne h.nn).mpr (h.centered.bound i)⟩

theorem Row.subtract (h : Row r x w A Y) (k : Row r x w B Z) (c : ℝ) :
    Row r x w (|c| * (A+B)) (fun i z => c*(Y i z - Z i z)) := by
  have hh (i : Cell n) := ((h.item i).sub (k.item i)).scale c
  refine ⟨mul_nonneg (abs_nonneg _) (add_nonneg h.nn k.nn),
    ⟨fun i => (hh i).meas,?_,?_,?_⟩,fun i =>
      measurable_const.mul ((h.local_meas i).sub (k.local_meas i))⟩
  · intro i
    rw [integral_const_mul,integral_sub ((h.centered.mem i).integrable (by norm_num))
      ((k.centered.mem i).integrable (by norm_num)),h.centered.mean,k.centered.mean]
    ring
  · exact fun i => ⟨(hh i).meas.aestronglyMeasurable,
      (hh i).bound.trans_lt ENNReal.ofReal_lt_top⟩
  intro i
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh i).bound).trans_eq
    (ENNReal.toReal_ofReal (hh i).nn)

end Critical.Tangent.FreeSum
