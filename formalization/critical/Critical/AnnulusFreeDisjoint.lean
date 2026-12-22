import Critical.AnnulusFreeRectangle
import Mathlib.Probability.Integration

/-! Independent local projections leave only two second-moment errors.
Near the diagonal one may use the two zero projections. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory PAM4D FixedMass Finset Metric
open scoped ENNReal FixedMass
local instance whirlDisjointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {a : ℝ}

def rms (μ : Measure Ω) (X : Ω → ℝ) : ℝ := (eLpNorm X 2 μ).toReal

theorem rms_pair (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    |∫ z, X z * Y z ∂μ| ≤ rms μ X * rms μ Y := by
  have ht := hx.integrable_mul hy
  have hp := eLpNorm_smul_le_mul_eLpNorm (p:=2) (q:=2) (r:=1) hy.1 hx.1
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top hx.2.ne hy.2.ne) hp
  rw [ENNReal.toReal_mul,eLpNorm_one_eq_lintegral_enorm] at hn
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_norm_eq_lintegral_enorm ht.1).trans_le hn)

def Factorized (μ : Measure Ω) (X Y : Ω → ℝ) (a : ℝ) : Prop :=
  ∃ X₀ Y₀ : Ω → ℝ, MemLp X₀ 2 μ ∧ MemLp Y₀ 2 μ ∧ IndepFun X₀ Y₀ μ ∧
    (∫ z, X₀ z ∂μ) = 0 ∧ rms μ (X-X₀)*rms μ Y + rms μ X₀*rms μ (Y-Y₀) ≤ a

variable [IsProbabilityMeasure μ]

theorem Factorized.charge (h : Factorized μ X Y a) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    |∫ z, X z * Y z ∂μ| ≤ a := by
  obtain ⟨X₀,Y₀,hm,hn,hi,he,hb⟩ := h
  have hz : (∫ z, X₀ z * Y₀ z ∂μ) = 0 := by
    change (∫ z, (X₀ * Y₀) z ∂μ) = 0
    rw [hi.integral_mul_of_integrable (hm.integrable (by norm_num)) (hn.integrable (by norm_num)),he,zero_mul]
  have hw : (∫ z, X z * Y z ∂μ) =
      (∫ z, (X-X₀) z * Y z ∂μ) + (∫ z, X₀ z * (Y-Y₀) z ∂μ) := by
    rw [show (fun z => X z * Y z) = fun z =>
      (X-X₀) z * Y z + X₀ z * (Y-Y₀) z + X₀ z * Y₀ z by funext z; simp only [Pi.sub_apply]; ring]
    have h₁ : Integrable (fun z => (X-X₀) z * Y z) μ := (hx.sub hm).integrable_mul hy
    have h₂ : Integrable (fun z => X₀ z * (Y-Y₀) z) μ := hm.integrable_mul (hy.sub hn)
    have h₃ : Integrable (fun z => X₀ z * Y₀ z) μ := hm.integrable_mul hn
    have ha : Integrable (fun z => (X-X₀) z * Y z + X₀ z * (Y-Y₀) z) μ := h₁.add h₂
    rw [integral_add ha h₃,hz,add_zero,integral_add h₁ h₂]
  rw [hw]
  exact (abs_add_le _ _).trans ((add_le_add (rms_pair (hx.sub hm) hy)
    (rms_pair hm (hy.sub hn))).trans hb)

variable {n : ℕ} [NeZero n] {x : UnitTorus} {ε : ℝ}

structure DisjointPatches (μ : Measure Ω) (x : UnitTorus) (F G : Cell n → Ω → ℝ)
    (ε : ℝ) : Prop where
  left : ∀ i, MemLp (F i) 2 μ
  right : ∀ j, MemLp (G j) 2 μ
  patches : ∃ (κ : ℝ) (hκ : 0 < κ) (B R : ℝ),
    0 ≤ B ∧ B * decayPrice hκ + (n:ℝ)^4*R ≤ ε ∧
    ∀ i j, Factorized μ (F i) (G j) (B * Real.exp (-κ * separation x i j) + R)

theorem DisjointPatches.bound {F G : Cell n → Ω → ℝ}
    (h : DisjointPatches μ x F G ε) :
    |∫ z, total F z * total G z ∂μ| ≤ ε := by
  obtain ⟨κ,hκ,B,R,hB,hR,he⟩ := h.patches
  exact Rectangle.product (x:=x) ⟨fun i j => (h.left i).integrable_mul (h.right j),
    κ,hκ,B,R,hB,hR,fun i j => (he i j).charge (h.left i) (h.right j)⟩

end Critical.Tangent.FreeSum
