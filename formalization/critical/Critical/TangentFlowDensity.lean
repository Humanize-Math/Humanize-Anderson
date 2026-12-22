import Critical.TangentFlowCharacter
import Critical.TangentFlowStencilIntegral


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowDensityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Return.Difference.Fourth
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

local notation "χ" => compactTorusCharacter 1

def charWeight (s : ℝ) (x : UnitTorus) := s + dist x 0 ^ 2 + dist x 0 ^ 4 / s

theorem char_weight (hs : 0 < s) (x : UnitTorus) :
    s ≤ charWeight s x ∧ dist x 0 ^ 2 ≤ charWeight s x ∧ dist x 0 ^ 4 ≤ s*charWeight s x := by
  unfold charWeight
  have hh : 0 ≤ dist x 0 ^ 4 / s := by positivity
  refine ⟨by linarith [sq_nonneg (dist x 0)],by linarith,?_⟩
  rw [mul_add,mul_div_cancel₀ _ hs.ne']
  exact le_add_of_nonneg_left (by positivity)

theorem char_stencil (hs : 0 < s) (x : UnitTorus) (c : ℂ) :
    Stencil s (2048*(charWeight s x * ‖c‖)) (charRow x c) := by
  obtain ⟨h₀,h₂,h₄⟩ := char_weight hs x
  have hw := hs.trans_le h₀
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [charRow,char_zero,mul_one]
    exact (mul_le_mul h₀ (Complex.abs_re_le_norm _) (abs_nonneg _) hw.le).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · intro k hk
    exact (char_second x c k hk).trans ((mul_le_mul_of_nonneg_left h₂
      (by positivity)).trans_eq (by ring))
  intro ds hd k
  have hh := char_fourth ds x c k
  rw [hd] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h₄ (norm_nonneg c)).trans
      (le_trans (le_mul_of_one_le_left (by positivity)
        (by norm_num : (1:ℝ) ≤ 2048)) (le_of_eq (by ring)))) (tariff_nonneg ds))

/-- The parameter space can be a product of spatial endpoints and
a source time. Only the displacement and the absolute weighted mass
are used. -/
def Density (s D : ℝ) (f : F) : Prop :=
  ∃ (ρ : Measure (UnitTorus × ℂ)),
    Integrable (fun p => charWeight s p.1 * ‖p.2‖) ρ ∧
    (∫ p, charWeight s p.1 * ‖p.2‖ ∂ρ) ≤ D ∧
    ∀ k, f k = ∫ p, charRow p.1 p.2 k ∂ρ

theorem Density.stencil (h : Density s D f) (hs : 0 < s) : Stencil s (2048*D) f := by
  obtain ⟨ρ,hi,hb,he⟩ := h
  have hh : ∀ k, Integrable (fun p : UnitTorus × ℂ => charRow p.1 p.2 k) ρ := by
    intro k
    have hc : Continuous (fun p : UnitTorus × ℂ => charRow p.1 p.2 k) :=
      Complex.continuous_re.comp (continuous_snd.mul ((χ_cont k).comp continuous_fst))
    refine (hi.const_mul s⁻¹).mono' hc.aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,compactTorusCharacter_norm,mul_one,← div_eq_inv_mul,le_div_iff₀ hs,mul_comm]
    exact mul_le_mul_of_nonneg_right (char_weight hs p.1).1 (norm_nonneg _)
  have he' := Stencil.integral (Y:=fun p => charRow p.1 p.2) hs.le hh (hi.const_mul 2048)
    (.of_forall fun p => char_stencil hs p.1 p.2)
  rw [funext he]
  exact he'.weaken hs.le (by rw [integral_const_mul];gcongr)

theorem Density.of_kernel {τ : Type*} [MeasurableSpace τ] (ρ : Measure τ)
    (x : τ → UnitTorus) (c : τ → ℂ) (hx : Measurable x) (hc : Measurable c)
    (hi : Integrable (fun z => charWeight s (x z) * ‖c z‖) ρ)
    (hb : (∫ z, charWeight s (x z) * ‖c z‖ ∂ρ) ≤ D)
    (he : ∀ k, f k = ∫ z, (c z * χ k (x z)).re ∂ρ) :
    Density s D f := by
  let T z := (x z, c z)
  have ht : Measurable T := hx.prodMk hc
  have hw : Continuous (fun p : UnitTorus × ℂ => charWeight s p.1 * ‖p.2‖) := by
    unfold charWeight
    fun_prop
  refine ⟨ρ.map T,(integrable_map_measure hw.aestronglyMeasurable ht.aemeasurable).mpr hi,?_,?_⟩
  · rw [integral_map ht.aemeasurable hw.aestronglyMeasurable]
    exact hb
  intro k
  have h : Continuous (fun p : UnitTorus × ℂ => charRow p.1 p.2 k) :=
    Complex.continuous_re.comp (continuous_snd.mul ((χ_cont k).comp continuous_fst))
  rw [integral_map ht.aemeasurable h.aestronglyMeasurable]
  exact he k

end Critical.Tangent.Cubic
