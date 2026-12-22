import Critical.AnnulusFreeBias
import Critical.AnnulusFreeTesting

/-! Localized rows with exact endpoint tests. Offset averaging is
performed separately from the index of the centre replacement errors. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass
local instance annularCostFitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance annularCostFitVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : Regions UnitTorus μ}
  {n L : ℕ} [NeZero n] {N θ C R g m H : ℝ} {hm : 4*L ≤ n}
  {v : View n N θ} {F : Ω → UnitTorusOperator} {s : Set Ω}
  {y : UnitTorus × UnitTorus}

def View.paired (v : View n N θ) (y : UnitTorus × UnitTorus)
    (F : Ω → UnitTorusOperator) (z : Ω) : ℂ :=
  ((v.w^2:ℝ):ℂ)⁻¹ * Weight.test v.positive v.active v.spans v.small v.a (F z) y

def sampled {Γ α : Type} [MeasurableSpace Γ] [Fintype α]
    (v : View n N θ) (hm : 4*L ≤ n) (y : UnitTorus × UnitTorus) (ν : Measure Γ)
    (a : ∀ x, Localized r α x N θ C R g m n) (u : ∀ x, Γ → ShiftRows r x N θ C R n)
    (x : UnitTorus) (z : Ω) :=
  (a x).read hm v y z + shifted_mean ν (u x) v y z

structure Samples (r : Regions UnitTorus μ) (C R g m H : ℝ)
    (hm : 4*L ≤ n) (v : View n N θ) (y : UnitTorus × UnitTorus)
    (F : Ω → UnitTorusOperator) (s : Set Ω) where
  α : Type
  [finite : Fintype α]
  Γ : Type
  [space : MeasurableSpace Γ]
  ν : Measure Γ
  [probability : IsProbabilityMeasure ν]
  core : ∀ x, Localized r α x N θ C R g m n
  replacement : ∀ x, Γ → ShiftRows r x N θ C R n
  change_meas : ∀ x, Measurable (fun p : Γ × Ω => (replacement x p.1).change v y p.2)
  full_meas : Measurable (Function.uncurry (sampled v hm y ν core replacement))
  error : Ω → ℝ
  price : Bill (μ.restrict s) error H
  formula : ∀ᵐ z ∂μ.restrict s, ‖v.paired y F z -
    ((∫ x, sampled v hm y ν core replacement x z : ℝ):ℂ)‖ ≤ error z

theorem Samples.estimate (u : Samples r C R g m H hm v y F s)
    (hp : Price N θ C) (hw : (2:ℝ)*L ≤ N^(θ/2)) (h : Displaces N θ C)
    (hl : Clearance N θ C n L) (hg : 0 < g)
    (hs : ∀ (k : Step L) (x : UnitTorus), L/(n:ℝ) ≤ dist x (x + displacement n k)) :
    eLpNorm (v.paired y F) 128 (μ.restrict s) ≤ ENNReal.ofReal
      ((N^θ)^(1/8:ℝ) * ((N^θ)⁻¹*R + |m|/g) + H) := by
  letI := u.finite
  letI := u.space
  letI := u.probability
  have hn := hl.positive
  have hr : 0 ≤ R := by
    by_contra! hR
    have hq : 0 < allowance N θ := lt_of_lt_of_le (by norm_num) hl.large
    exact (not_lt_of_ge (u.core 0).signal.nn) (mul_neg_of_pos_of_neg hq hR)
  have he (x : UnitTorus) := (u.core x).with_bias hm v y hp hw h hl hr hg
    (fun i k => hl.separation.trans (hs k _)) u.ν (u.replacement x) (u.change_meas x)
  have ha := average_bill (ν:=(volume : Measure UnitTorus))
    (Y:=sampled v hm y u.ν u.core u.replacement) u.full_meas (he 0).nn (fun x => (he x).bound)
  apply ha.compare u.price
  filter_upwards [u.formula] with z hz
  have hh := sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hz)
  rw [Complex.norm_real,Real.norm_eq_abs,add_comm] at hh
  exact hh

end Critical.Tangent.FreeSum
