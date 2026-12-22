import Critical.AnnulusFreeTwinRows

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Metric Even Even.Pieces
open scoped ENNReal FixedMass
local instance whirlRarePatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {Ω : Type} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {x : UnitTorus}
    {r : Regions UnitTorus μ} {X : Ω → ℝ} {a κ U V R T ε : ℝ} {F G : Cell n → Ω → ℝ}

variable {N A H g : ℝ}

/-- The two estimates needed for cell decorrelation. -/
structure DistantRows (r : Regions UnitTorus μ) (x : UnitTorus) (F : Cell n → Ω → ℝ)
    (N U R : ℝ) : Prop where
  size : ∀ i, Bound μ 2 (F i) U
  window : ∀ (h : ∀ s, r.info s ≤ m) (i j : Cell n), N^12 < separation x i j →
    Bound (refreshed r (tile x i) (tile x j) h) 2
      (fun z => F i z.1 - F i z.2) R

theorem DistantRows.twin (h : DistantRows r x F N U R) (hn : 0 < N) (hr : 0 ≤ R) :
    TwinRows r x F ((N^12)⁻¹) (8*U) R := by
  have hu := (h.size 0).pos
  refine ⟨fun i => (h.size i).mono (by linarith),?_⟩
  intro hm i j
  rcases lt_or_ge (N^12) (separation x i j) with he|he
  · exact (h.window hm i j he).mono (le_add_of_nonneg_left (by positivity))
  let a := hm (ball (tile x i) (dist (tile x i) (tile x j)/3))
  have hi := h.size i
  refine ((hi.lift _ (Twin.first μ a)).sub (hi.lift _ (Twin.second μ a)) (by decide)).mono ?_
  have h₀ : Real.exp ((1:ℝ)/2) ≤ 2 := by
    rw [show (1:ℝ)/2 = -(-(1/2)) by ring,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (by positivity)]
    linarith only [Real.add_one_le_exp (-(1/2))]
  have h₁ := pow_le_pow_left₀ (Real.exp_pos _).le h₀ 2
  rw [sq,←Real.exp_add,add_halves] at h₁
  have hn' : 0 < N^12 := by positivity
  have h₂ : (1:ℝ)/4 ≤ Real.exp (-(N^12)⁻¹ * separation x i j) := by
    rw [neg_mul,Real.exp_neg,←one_div]
    refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
    exact (Real.exp_le_exp.mpr ((inv_mul_le_iff₀ hn').mpr (by rwa [mul_one]))).trans
      (by linarith only [h₁])
  linarith only [hr,mul_le_mul_of_nonneg_left h₂ hu]

def RareVolume (N : ℝ) : Prop := ∀ hN : 0 < (N^12)⁻¹, decayPrice hN ≤ N^49

omit [NeZero n] in
private theorem patch_rate (hn : 64 ≤ N) (hA : N ≤ A)
    (hlarge : 4*N^260 ≤ Real.exp N) (hN : (n:ℝ) ≤ Real.exp (2*A)) :
    (n:ℝ)^4*Real.exp (-14*A) ≤ (N^12)⁻¹ := by
  have h : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le h
  have he : N^12 ≤ Real.exp (6*A) :=
    ((pow_le_pow_right₀ h (by decide : (12:ℕ) ≤ 260)).trans
      (show N^260 ≤ Real.exp N by linarith only [hlarge,Real.exp_pos N])).trans
      (Real.exp_le_exp.mpr (by linarith only [hn,hA]))
  calc
    _ ≤ Real.exp (2*A)^4 * Real.exp (-14*A) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hN 4) (Real.exp_pos _).le
    _ = (Real.exp (6*A))⁻¹ := by rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_neg]; norm_num; ring_nf
    _ ≤ _ := inv_anti₀ (by positivity) he

private theorem patch_sum (hn : 64 ≤ N) (hH : 0 ≤ H) (hg : 1 ≤ g*(2*N)) :
    3*(8*(N^(-60:ℝ)*H))*(8*N^2)*N^49 + (N^12)⁻¹*(8*N^2+(8+8))*H ≤
      (g*H/N^6)/4 := by
  have hp : 0 < N := by linarith
  have hv : N^(-60:ℝ) = (N^60)⁻¹ := by
    rw [Real.rpow_neg hp.le,show (60:ℝ)=(↑(60:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [hv]
  have hcost : 192*N^3+8*N^2+(8+8) ≤ g*N^6/4 := by
    have h₁ : 192*N^3+8*N^2+(8+8) ≤ 216*N^3 := by
      have hh : 1 ≤ N := by linarith
      linarith only [pow_le_pow_right₀ hh (show (2:ℕ) ≤ 3 by decide),one_le_pow₀ (n:=3) hh]
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) hn 2
    have h₃ := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hp.le 3)
    have h₄ := mul_le_mul_of_nonneg_right hg (pow_nonneg hp.le 5)
    linarith only [h₁,h₃,h₄,pow_nonneg hp.le 3]
  calc
    _ = (192*N^3+8*N^2+(8+8)) * H / N^12 := by field_simp; ring
    _ ≤ (g*N^6/4)*H/N^12 := by gcongr
    _ = _ := by field_simp; ring

theorem rare_budget (hn : 64 ≤ N) (hA : N ≤ A)
    (hlarge : 4*N^260 ≤ Real.exp N) (hvol : RareVolume N)
    (hN : (n:ℝ) ≤ Real.exp (2*A)) (hH : 0 ≤ H) (hg : 1 ≤ g*(2*N))
    (hf : DistantRows r x F N (N^(-60:ℝ)*H) (Real.exp (-14*A)*H))
    (hb : DistantRows r x G N (N^2) (Real.exp (-14*A))) :
    TwinBudget r x F G ((g*H/N^6)/4) := by
  have hp : 0 < N := by linarith
  have hk : 0 < (N^12)⁻¹ := by positivity
  refine ⟨_,hk,_,_,_,_,?_,hf.twin hp (by positivity),hb.twin hp (by positivity)⟩
  have ht := patch_rate hn hA hlarge hN
  have hl := hvol hk
  have hu : N^(-60:ℝ)*H ≤ H := mul_le_of_le_one_left hH
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hl (by positivity)) ?_)
    (patch_sum hn hH hg)
  calc
    _ ≤ (n:ℝ)^4*(Real.exp (-14*A)*H*(8*N^2) +
      (8*H+8*H)*Real.exp (-14*A)) := by gcongr
    _ = (n:ℝ)^4*Real.exp (-14*A)*(8*N^2+(8+8))*H := by ring
    _ ≤ _ := by gcongr

end Critical.Tangent.FreeSum
